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
theorem segment016_000 : Segment quarter 16 0 32 20288 :=
  Segment.checked 0 32 20288 [
    ⟨57, [⟨0,8⟩, ⟨60,507⟩]⟩, ⟨64, [⟨0,24⟩, ⟨60,506⟩]⟩,
    ⟨71, [⟨0,37⟩, ⟨58,505⟩]⟩, ⟨78, [⟨0,48⟩, ⟨48,60⟩, ⟨60,505⟩]⟩,
    ⟨85, [⟨0,48⟩, ⟨48,72⟩, ⟨72,504⟩]⟩, ⟨92, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩,
    ⟨98, [⟨0,48⟩, ⟨48,96⟩, ⟨96,501⟩]⟩, ⟨105, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨112, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨118, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨124, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨131, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨137, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨143, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨149, [⟨0,96⟩, ⟨96,489⟩]⟩, ⟨155, [⟨0,96⟩, ⟨96,488⟩]⟩,
    ⟨161, [⟨0,96⟩, ⟨96,384⟩, ⟨384,486⟩]⟩, ⟨167, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩,
    ⟨172, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩, ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩,
    ⟨183, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨189, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨194, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨199, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨204, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨209, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,449⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_032 : Segment quarter 16 32 64 20980 :=
  Segment.checked 32 64 20980 [
    ⟨238, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,385⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,381⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨279, [⟨0,336⟩, ⟨336,372⟩]⟩, ⟨279, [⟨0,336⟩, ⟨336,368⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,363⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,359⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,354⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,350⟩]⟩,
    ⟨275, [⟨0,342⟩, ⟨342,345⟩]⟩, ⟨273, [⟨0,340⟩]⟩,
    ⟨272, [⟨0,335⟩]⟩, ⟨270, [⟨0,330⟩]⟩,
    ⟨268, [⟨0,325⟩]⟩,
    ⟨266, [⟨0,320⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_064 : Segment quarter 16 64 96 12299 :=
  Segment.checked 64 96 12299 [
    ⟨263, [⟨0,315⟩]⟩, ⟨260, [⟨0,310⟩]⟩,
    ⟨258, [⟨0,304⟩]⟩, ⟨254, [⟨0,299⟩]⟩,
    ⟨251, [⟨0,293⟩]⟩, ⟨248, [⟨0,288⟩]⟩,
    ⟨244, [⟨0,282⟩]⟩, ⟨240, [⟨0,276⟩]⟩,
    ⟨236, [⟨0,270⟩]⟩, ⟨231, [⟨0,264⟩]⟩,
    ⟨227, [⟨0,258⟩]⟩, ⟨222, [⟨0,251⟩]⟩,
    ⟨216, [⟨0,245⟩]⟩, ⟨211, [⟨0,238⟩]⟩,
    ⟨205, [⟨0,231⟩]⟩, ⟨199, [⟨0,224⟩]⟩,
    ⟨193, [⟨0,217⟩]⟩, ⟨187, [⟨0,209⟩]⟩,
    ⟨180, [⟨0,201⟩]⟩, ⟨172, [⟨0,193⟩]⟩,
    ⟨165, [⟨0,185⟩]⟩, ⟨157, [⟨0,176⟩]⟩,
    ⟨148, [⟨0,166⟩]⟩, ⟨139, [⟨0,156⟩]⟩,
    ⟨129, [⟨0,146⟩]⟩, ⟨119, [⟨0,134⟩]⟩,
    ⟨107, [⟨0,121⟩]⟩, ⟨95, [⟨0,107⟩]⟩,
    ⟨80, [⟨0,91⟩]⟩, ⟨62, [⟨0,71⟩]⟩,
    ⟨38, [⟨0,42⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_096 : Segment quarter 16 96 128 2120 :=
  Segment.checked 96 128 2120 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨203,252⟩]⟩,
    ⟨0, [⟨190,262⟩]⟩, ⟨0, [⟨180,269⟩]⟩,
    ⟨0, [⟨171,275⟩]⟩, ⟨0, [⟨163,280⟩]⟩,
    ⟨0, [⟨156,284⟩]⟩, ⟨0, [⟨149,288⟩]⟩,
    ⟨0, [⟨142,291⟩]⟩, ⟨0, [⟨136,294⟩]⟩,
    ⟨0, [⟨130,297⟩]⟩, ⟨0, [⟨125,299⟩]⟩,
    ⟨0, [⟨119,302⟩]⟩, ⟨0, [⟨114,304⟩]⟩,
    ⟨0, [⟨108,305⟩]⟩,
    ⟨0, [⟨103,307⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_128 : Segment quarter 16 128 160 8434 :=
  Segment.checked 128 160 8434 [
    ⟨0, [⟨98,308⟩]⟩, ⟨0, [⟨94,310⟩]⟩,
    ⟨0, [⟨89,311⟩]⟩, ⟨0, [⟨84,311⟩]⟩,
    ⟨0, [⟨80,312⟩]⟩, ⟨0, [⟨76,313⟩]⟩,
    ⟨0, [⟨71,313⟩]⟩, ⟨0, [⟨67,314⟩]⟩,
    ⟨0, [⟨63,314⟩]⟩, ⟨0, [⟨59,314⟩]⟩,
    ⟨0, [⟨56,314⟩]⟩, ⟨0, [⟨52,314⟩]⟩,
    ⟨0, [⟨48,313⟩]⟩, ⟨0, [⟨45,313⟩]⟩,
    ⟨0, [⟨41,312⟩]⟩, ⟨0, [⟨38,311⟩]⟩,
    ⟨0, [⟨35,310⟩]⟩, ⟨0, [⟨32,309⟩]⟩,
    ⟨0, [⟨29,308⟩]⟩, ⟨0, [⟨26,307⟩]⟩,
    ⟨0, [⟨23,306⟩]⟩, ⟨0, [⟨21,304⟩]⟩,
    ⟨0, [⟨19,303⟩]⟩, ⟨0, [⟨16,301⟩]⟩,
    ⟨0, [⟨15,299⟩]⟩, ⟨0, [⟨13,297⟩]⟩,
    ⟨0, [⟨11,295⟩]⟩, ⟨0, [⟨10,293⟩]⟩,
    ⟨0, [⟨9,291⟩]⟩, ⟨0, [⟨9,289⟩]⟩,
    ⟨0, [⟨8,286⟩]⟩,
    ⟨0, [⟨8,284⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_160 : Segment quarter 16 160 192 10145 :=
  Segment.checked 160 192 10145 [
    ⟨0, [⟨8,281⟩]⟩, ⟨37, [⟨8,278⟩]⟩,
    ⟨53, [⟨8,275⟩]⟩, ⟨65, [⟨8,272⟩]⟩,
    ⟨74, [⟨7,269⟩]⟩, ⟨82, [⟨6,266⟩]⟩,
    ⟨89, [⟨4,262⟩]⟩, ⟨95, [⟨0,259⟩]⟩,
    ⟨101, [⟨0,255⟩]⟩, ⟨106, [⟨0,251⟩]⟩,
    ⟨110, [⟨0,247⟩]⟩, ⟨114, [⟨0,243⟩]⟩,
    ⟨117, [⟨0,239⟩]⟩, ⟨120, [⟨0,234⟩]⟩,
    ⟨122, [⟨0,230⟩]⟩, ⟨125, [⟨0,225⟩]⟩,
    ⟨126, [⟨0,220⟩]⟩, ⟨127, [⟨0,215⟩]⟩,
    ⟨128, [⟨0,210⟩]⟩, ⟨129, [⟨0,204⟩]⟩,
    ⟨129, [⟨0,199⟩]⟩, ⟨128, [⟨0,193⟩]⟩,
    ⟨127, [⟨0,187⟩]⟩, ⟨126, [⟨0,181⟩]⟩,
    ⟨124, [⟨0,174⟩]⟩, ⟨121, [⟨0,167⟩]⟩,
    ⟨118, [⟨0,160⟩]⟩, ⟨115, [⟨0,153⟩]⟩,
    ⟨111, [⟨0,145⟩]⟩, ⟨106, [⟨0,136⟩]⟩,
    ⟨101, [⟨0,127⟩]⟩,
    ⟨94, [⟨0,117⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_192 : Segment quarter 16 192 224 726 :=
  Segment.checked 192 224 726 [
    ⟨87, [⟨0,107⟩]⟩, ⟨79, [⟨0,95⟩]⟩,
    ⟨69, [⟨0,82⟩]⟩, ⟨57, [⟨0,66⟩]⟩,
    ⟨40, [⟨0,44⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment016_224 : Segment quarter 16 224 256 0 :=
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
theorem segment016_256 : Segment quarter 16 256 288 0 :=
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
theorem segment016_288 : Segment quarter 16 288 320 3843 :=
  Segment.checked 288 320 3843 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨15, []⟩,
    ⟨39, [⟨0,41⟩]⟩, ⟨53, [⟨0,60⟩]⟩,
    ⟨63, [⟨0,75⟩]⟩, ⟨71, [⟨0,86⟩]⟩,
    ⟨77, [⟨0,97⟩]⟩, ⟨83, [⟨0,106⟩]⟩,
    ⟨87, [⟨0,115⟩]⟩, ⟨91, [⟨0,123⟩]⟩,
    ⟨94, [⟨0,130⟩]⟩, ⟨97, [⟨0,137⟩]⟩,
    ⟨99, [⟨0,144⟩]⟩, ⟨100, [⟨0,150⟩]⟩,
    ⟨101, [⟨0,156⟩]⟩, ⟨101, [⟨0,162⟩]⟩,
    ⟨100, [⟨0,167⟩]⟩, ⟨99, [⟨0,173⟩]⟩,
    ⟨97, [⟨0,178⟩]⟩,
    ⟨94, [⟨0,182⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_320 : Segment quarter 16 320 352 7325 :=
  Segment.checked 320 352 7325 [
    ⟨92, [⟨0,187⟩]⟩, ⟨88, [⟨0,191⟩]⟩,
    ⟨84, [⟨0,196⟩]⟩, ⟨79, [⟨6,200⟩]⟩,
    ⟨73, [⟨8,204⟩]⟩, ⟨67, [⟨9,207⟩]⟩,
    ⟨58, [⟨10,211⟩]⟩, ⟨48, [⟨10,214⟩]⟩,
    ⟨34, [⟨10,218⟩]⟩, ⟨0, [⟨10,221⟩]⟩,
    ⟨0, [⟨10,224⟩]⟩, ⟨0, [⟨10,227⟩]⟩,
    ⟨0, [⟨10,229⟩]⟩, ⟨0, [⟨10,232⟩]⟩,
    ⟨0, [⟨11,234⟩]⟩, ⟨0, [⟨13,236⟩]⟩,
    ⟨0, [⟨14,238⟩]⟩, ⟨0, [⟨16,240⟩]⟩,
    ⟨0, [⟨18,242⟩]⟩, ⟨0, [⟨21,244⟩]⟩,
    ⟨0, [⟨23,245⟩]⟩, ⟨0, [⟨26,247⟩]⟩,
    ⟨0, [⟨29,248⟩]⟩, ⟨0, [⟨32,249⟩]⟩,
    ⟨0, [⟨35,250⟩]⟩, ⟨0, [⟨39,251⟩]⟩,
    ⟨0, [⟨42,251⟩]⟩, ⟨0, [⟨46,252⟩]⟩,
    ⟨0, [⟨50,252⟩]⟩, ⟨0, [⟨54,252⟩]⟩,
    ⟨0, [⟨59,252⟩]⟩,
    ⟨0, [⟨63,252⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_352 : Segment quarter 16 352 384 1838 :=
  Segment.checked 352 384 1838 [
    ⟨0, [⟨68,251⟩]⟩, ⟨0, [⟨72,251⟩]⟩,
    ⟨0, [⟨77,250⟩]⟩, ⟨0, [⟨83,248⟩]⟩,
    ⟨0, [⟨88,247⟩]⟩, ⟨0, [⟨94,245⟩]⟩,
    ⟨0, [⟨100,243⟩]⟩, ⟨0, [⟨106,241⟩]⟩,
    ⟨0, [⟨113,238⟩]⟩, ⟨0, [⟨120,234⟩]⟩,
    ⟨0, [⟨128,230⟩]⟩, ⟨0, [⟨137,225⟩]⟩,
    ⟨0, [⟨147,219⟩]⟩, ⟨0, [⟨160,209⟩]⟩,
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
theorem segment016_384 : Segment quarter 16 384 416 3132 :=
  Segment.checked 384 416 3132 [
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨112, [⟨0,128⟩]⟩, ⟨123, [⟨0,140⟩]⟩,
    ⟨133, [⟨0,152⟩]⟩, ⟨143, [⟨0,163⟩]⟩,
    ⟨152, [⟨0,173⟩]⟩, ⟨160, [⟨0,183⟩]⟩,
    ⟨168, [⟨0,192⟩]⟩,
    ⟨175, [⟨0,201⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_416 : Segment quarter 16 416 448 17603 :=
  Segment.checked 416 448 17603 [
    ⟨182, [⟨0,209⟩]⟩, ⟨189, [⟨0,217⟩]⟩,
    ⟨195, [⟨0,225⟩]⟩, ⟨201, [⟨0,233⟩]⟩,
    ⟨207, [⟨0,240⟩]⟩, ⟨212, [⟨0,247⟩]⟩,
    ⟨217, [⟨0,254⟩]⟩, ⟨222, [⟨0,261⟩]⟩,
    ⟨226, [⟨0,267⟩]⟩, ⟨231, [⟨0,274⟩]⟩,
    ⟨235, [⟨0,280⟩]⟩, ⟨238, [⟨0,286⟩]⟩,
    ⟨242, [⟨0,292⟩]⟩, ⟨245, [⟨0,298⟩]⟩,
    ⟨248, [⟨0,304⟩]⟩, ⟨251, [⟨0,310⟩]⟩,
    ⟨254, [⟨0,315⟩]⟩, ⟨256, [⟨0,321⟩]⟩,
    ⟨258, [⟨0,326⟩]⟩, ⟨260, [⟨0,331⟩]⟩,
    ⟨262, [⟨0,336⟩]⟩, ⟨263, [⟨0,341⟩]⟩,
    ⟨265, [⟨0,346⟩]⟩, ⟨266, [⟨0,351⟩]⟩,
    ⟨267, [⟨0,356⟩]⟩, ⟨267, [⟨0,361⟩]⟩,
    ⟨268, [⟨0,366⟩]⟩, ⟨268, [⟨0,370⟩]⟩,
    ⟨267, [⟨0,375⟩]⟩, ⟨267, [⟨0,379⟩]⟩,
    ⟨266, [⟨0,383⟩]⟩,
    ⟨266, [⟨0,388⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_448 : Segment quarter 16 448 480 21249 :=
  Segment.checked 448 480 21249 [
    ⟨265, [⟨0,392⟩]⟩, ⟨263, [⟨0,384⟩, ⟨384,396⟩]⟩,
    ⟨262, [⟨0,384⟩, ⟨384,400⟩]⟩, ⟨260, [⟨0,384⟩, ⟨384,404⟩]⟩,
    ⟨259, [⟨0,384⟩, ⟨384,408⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨207, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨202, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨193, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨188, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨183, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨178, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨172, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨167, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨161, [⟨0,192⟩, ⟨192,483⟩]⟩,
    ⟨156, [⟨0,192⟩, ⟨192,485⟩]⟩,
    ⟨150, [⟨0,192⟩, ⟨192,487⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment016_480 : Segment quarter 16 480 512 17120 :=
  Segment.checked 480 512 17120 [
    ⟨144, [⟨0,192⟩, ⟨192,488⟩]⟩, ⟨138, [⟨0,192⟩, ⟨192,490⟩]⟩,
    ⟨132, [⟨0,192⟩, ⟨192,492⟩]⟩, ⟨126, [⟨0,192⟩, ⟨192,494⟩]⟩,
    ⟨119, [⟨0,192⟩, ⟨192,495⟩]⟩, ⟨113, [⟨0,192⟩, ⟨192,497⟩]⟩,
    ⟨107, [⟨0,384⟩, ⟨384,498⟩]⟩, ⟨100, [⟨0,499⟩]⟩,
    ⟨94, [⟨0,501⟩]⟩, ⟨87, [⟨0,502⟩]⟩,
    ⟨80, [⟨0,503⟩]⟩, ⟨73, [⟨0,504⟩]⟩,
    ⟨66, [⟨20,505⟩]⟩, ⟨59, [⟨28,506⟩]⟩,
    ⟨52, [⟨31,507⟩]⟩, ⟨45, [⟨33,507⟩]⟩,
    ⟨37, [⟨34,508⟩]⟩, ⟨30, [⟨35,509⟩]⟩,
    ⟨21, [⟨36,509⟩]⟩, ⟨11, [⟨37,510⟩]⟩,
    ⟨0, [⟨38,510⟩]⟩, ⟨0, [⟨39,510⟩]⟩,
    ⟨0, [⟨40,510⟩]⟩, ⟨0, [⟨42,511⟩]⟩,
    ⟨0, [⟨44,510⟩]⟩, ⟨0, [⟨47,510⟩]⟩,
    ⟨7, [⟨49,510⟩]⟩, ⟨18, [⟨52,510⟩]⟩,
    ⟨27, [⟨54,509⟩]⟩, ⟨35, [⟨56,509⟩]⟩,
    ⟨42, [⟨58,508⟩]⟩,
    ⟨50, [⟨59,508⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row016 : Segment quarter 16 0 512 147102 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment016_000 segment016_032) (Segment.join segment016_064 segment016_096)) (Segment.join (Segment.join segment016_128 segment016_160) (Segment.join segment016_192 segment016_224))) (Segment.join (Segment.join (Segment.join segment016_256 segment016_288) (Segment.join segment016_320 segment016_352)) (Segment.join (Segment.join segment016_384 segment016_416) (Segment.join segment016_448 segment016_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_000 : Segment quarter 17 0 32 20373 :=
  Segment.checked 0 32 20373 [
    ⟨60, [⟨0,19⟩, ⟨61,507⟩]⟩, ⟨68, [⟨0,31⟩, ⟨60,506⟩]⟩,
    ⟨75, [⟨0,44⟩, ⟨58,505⟩]⟩, ⟨81, [⟨0,48⟩, ⟨48,72⟩, ⟨72,504⟩]⟩,
    ⟨88, [⟨0,72⟩, ⟨72,503⟩]⟩, ⟨95, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩,
    ⟨102, [⟨0,96⟩, ⟨96,501⟩]⟩, ⟨108, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨115, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨121, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨128, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨134, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨140, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨146, [⟨0,96⟩, ⟨96,490⟩]⟩,
    ⟨152, [⟨0,96⟩, ⟨96,488⟩]⟩, ⟨158, [⟨0,96⟩, ⟨96,384⟩, ⟨384,487⟩]⟩,
    ⟨164, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩, ⟨170, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩,
    ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩, ⟨181, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨186, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨191, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨197, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨202, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,447⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_032 : Segment quarter 17 32 64 20939 :=
  Segment.checked 32 64 20939 [
    ⟨240, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,379⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨279, [⟨0,336⟩, ⟨336,370⟩]⟩, ⟨279, [⟨0,336⟩, ⟨336,366⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,361⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,357⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,352⟩]⟩, ⟨276, [⟨0,336⟩, ⟨336,347⟩]⟩,
    ⟨274, [⟨0,336⟩, ⟨336,343⟩]⟩, ⟨273, [⟨0,338⟩]⟩,
    ⟨271, [⟨0,333⟩]⟩, ⟨269, [⟨0,328⟩]⟩,
    ⟨267, [⟨0,323⟩]⟩,
    ⟨265, [⟨0,318⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_064 : Segment quarter 17 64 96 12059 :=
  Segment.checked 64 96 12059 [
    ⟨262, [⟨0,313⟩]⟩, ⟨259, [⟨0,307⟩]⟩,
    ⟨256, [⟨0,302⟩]⟩, ⟨253, [⟨0,296⟩]⟩,
    ⟨250, [⟨0,291⟩]⟩, ⟨246, [⟨0,285⟩]⟩,
    ⟨242, [⟨0,279⟩]⟩, ⟨238, [⟨0,273⟩]⟩,
    ⟨234, [⟨0,267⟩]⟩, ⟨229, [⟨0,261⟩]⟩,
    ⟨225, [⟨0,255⟩]⟩, ⟨220, [⟨0,248⟩]⟩,
    ⟨214, [⟨0,242⟩]⟩, ⟨209, [⟨0,235⟩]⟩,
    ⟨203, [⟨0,228⟩]⟩, ⟨197, [⟨0,221⟩]⟩,
    ⟨190, [⟨0,214⟩]⟩, ⟨184, [⟨0,206⟩]⟩,
    ⟨177, [⟨0,198⟩]⟩, ⟨169, [⟨0,190⟩]⟩,
    ⟨161, [⟨0,181⟩]⟩, ⟨153, [⟨0,172⟩]⟩,
    ⟨145, [⟨0,162⟩]⟩, ⟨135, [⟨0,152⟩]⟩,
    ⟨125, [⟨0,141⟩]⟩, ⟨114, [⟨0,129⟩]⟩,
    ⟨102, [⟨0,116⟩]⟩, ⟨89, [⟨0,101⟩]⟩,
    ⟨73, [⟨0,83⟩]⟩, ⟨54, [⟨0,61⟩]⟩,
    ⟨21, [⟨0,21⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_096 : Segment quarter 17 96 128 2330 :=
  Segment.checked 96 128 2330 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨204,253⟩]⟩, ⟨0, [⟨191,263⟩]⟩,
    ⟨0, [⟨181,270⟩]⟩, ⟨0, [⟨172,276⟩]⟩,
    ⟨0, [⟨164,281⟩]⟩, ⟨0, [⟨157,285⟩]⟩,
    ⟨0, [⟨150,289⟩]⟩, ⟨0, [⟨144,293⟩]⟩,
    ⟨0, [⟨137,296⟩]⟩, ⟨0, [⟨132,298⟩]⟩,
    ⟨0, [⟨126,301⟩]⟩, ⟨0, [⟨120,303⟩]⟩,
    ⟨0, [⟨115,305⟩]⟩, ⟨0, [⟨110,307⟩]⟩,
    ⟨0, [⟨105,308⟩]⟩,
    ⟨0, [⟨100,310⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_128 : Segment quarter 17 128 160 8537 :=
  Segment.checked 128 160 8537 [
    ⟨0, [⟨95,311⟩]⟩, ⟨0, [⟨90,312⟩]⟩,
    ⟨0, [⟨86,313⟩]⟩, ⟨0, [⟨81,314⟩]⟩,
    ⟨0, [⟨77,314⟩]⟩, ⟨0, [⟨73,315⟩]⟩,
    ⟨0, [⟨68,315⟩]⟩, ⟨0, [⟨64,316⟩]⟩,
    ⟨0, [⟨60,316⟩]⟩, ⟨0, [⟨57,316⟩]⟩,
    ⟨0, [⟨53,315⟩]⟩, ⟨0, [⟨49,315⟩]⟩,
    ⟨0, [⟨46,314⟩]⟩, ⟨0, [⟨42,314⟩]⟩,
    ⟨0, [⟨39,313⟩]⟩, ⟨0, [⟨36,312⟩]⟩,
    ⟨0, [⟨33,311⟩]⟩, ⟨0, [⟨30,310⟩]⟩,
    ⟨0, [⟨27,309⟩]⟩, ⟨0, [⟨24,308⟩]⟩,
    ⟨0, [⟨22,306⟩]⟩, ⟨0, [⟨19,305⟩]⟩,
    ⟨0, [⟨17,303⟩]⟩, ⟨0, [⟨15,302⟩]⟩,
    ⟨0, [⟨13,300⟩]⟩, ⟨0, [⟨12,298⟩]⟩,
    ⟨0, [⟨10,296⟩]⟩, ⟨0, [⟨9,294⟩]⟩,
    ⟨0, [⟨9,291⟩]⟩, ⟨0, [⟨8,289⟩]⟩,
    ⟨0, [⟨8,286⟩]⟩,
    ⟨0, [⟨8,284⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_160 : Segment quarter 17 160 192 10195 :=
  Segment.checked 160 192 10195 [
    ⟨30, [⟨8,281⟩]⟩, ⟨48, [⟨8,278⟩]⟩,
    ⟨61, [⟨8,275⟩]⟩, ⟨71, [⟨8,272⟩]⟩,
    ⟨80, [⟨7,268⟩]⟩, ⟨87, [⟨5,265⟩]⟩,
    ⟨94, [⟨0,262⟩]⟩, ⟨99, [⟨0,258⟩]⟩,
    ⟨104, [⟨0,254⟩]⟩, ⟨109, [⟨0,250⟩]⟩,
    ⟨113, [⟨0,246⟩]⟩, ⟨116, [⟨0,242⟩]⟩,
    ⟨120, [⟨0,238⟩]⟩, ⟨122, [⟨0,233⟩]⟩,
    ⟨124, [⟨0,228⟩]⟩, ⟨126, [⟨0,224⟩]⟩,
    ⟨128, [⟨0,219⟩]⟩, ⟨129, [⟨0,214⟩]⟩,
    ⟨130, [⟨0,208⟩]⟩, ⟨130, [⟨0,203⟩]⟩,
    ⟨129, [⟨0,197⟩]⟩, ⟨129, [⟨0,191⟩]⟩,
    ⟨127, [⟨0,185⟩]⟩, ⟨126, [⟨0,179⟩]⟩,
    ⟨123, [⟨0,172⟩]⟩, ⟨121, [⟨0,165⟩]⟩,
    ⟨117, [⟨0,158⟩]⟩, ⟨114, [⟨0,150⟩]⟩,
    ⟨109, [⟨0,142⟩]⟩, ⟨104, [⟨0,133⟩]⟩,
    ⟨99, [⟨0,124⟩]⟩,
    ⟨92, [⟨0,114⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_192 : Segment quarter 17 192 224 666 :=
  Segment.checked 192 224 666 [
    ⟨84, [⟨0,103⟩]⟩, ⟨76, [⟨0,90⟩]⟩,
    ⟨65, [⟨0,76⟩]⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨31, [⟨0,32⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment017_224 : Segment quarter 17 224 256 0 :=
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
theorem segment017_256 : Segment quarter 17 256 288 0 :=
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
theorem segment017_288 : Segment quarter 17 288 320 3941 :=
  Segment.checked 288 320 3941 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨27, [⟨0,23⟩]⟩,
    ⟨45, [⟨0,49⟩]⟩, ⟨57, [⟨0,66⟩]⟩,
    ⟨66, [⟨0,79⟩]⟩, ⟨73, [⟨0,90⟩]⟩,
    ⟨79, [⟨0,100⟩]⟩, ⟨84, [⟨0,109⟩]⟩,
    ⟨88, [⟨0,118⟩]⟩, ⟨92, [⟨0,125⟩]⟩,
    ⟨95, [⟨0,133⟩]⟩, ⟨97, [⟨0,140⟩]⟩,
    ⟨99, [⟨0,146⟩]⟩, ⟨100, [⟨0,152⟩]⟩,
    ⟨100, [⟨0,158⟩]⟩, ⟨99, [⟨0,164⟩]⟩,
    ⟨98, [⟨0,169⟩]⟩, ⟨97, [⟨0,174⟩]⟩,
    ⟨95, [⟨0,179⟩]⟩,
    ⟨92, [⟨0,184⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_320 : Segment quarter 17 320 352 7204 :=
  Segment.checked 320 352 7204 [
    ⟨89, [⟨0,188⟩]⟩, ⟨85, [⟨0,192⟩]⟩,
    ⟨80, [⟨5,196⟩]⟩, ⟨75, [⟨8,200⟩]⟩,
    ⟨69, [⟨9,204⟩]⟩, ⟨61, [⟨10,208⟩]⟩,
    ⟨52, [⟨10,211⟩]⟩, ⟨39, [⟨10,215⟩]⟩,
    ⟨19, [⟨10,218⟩]⟩, ⟨0, [⟨10,221⟩]⟩,
    ⟨0, [⟨10,224⟩]⟩, ⟨0, [⟨10,226⟩]⟩,
    ⟨0, [⟨10,229⟩]⟩, ⟨0, [⟨11,231⟩]⟩,
    ⟨0, [⟨12,234⟩]⟩, ⟨0, [⟨14,236⟩]⟩,
    ⟨0, [⟨15,238⟩]⟩, ⟨0, [⟨17,240⟩]⟩,
    ⟨0, [⟨20,241⟩]⟩, ⟨0, [⟨22,243⟩]⟩,
    ⟨0, [⟨25,244⟩]⟩, ⟨0, [⟨28,246⟩]⟩,
    ⟨0, [⟨31,247⟩]⟩, ⟨0, [⟨34,248⟩]⟩,
    ⟨0, [⟨38,249⟩]⟩, ⟨0, [⟨41,249⟩]⟩,
    ⟨0, [⟨45,250⟩]⟩, ⟨0, [⟨49,250⟩]⟩,
    ⟨0, [⟨53,250⟩]⟩, ⟨0, [⟨57,250⟩]⟩,
    ⟨0, [⟨62,250⟩]⟩,
    ⟨0, [⟨66,249⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_352 : Segment quarter 17 352 384 1655 :=
  Segment.checked 352 384 1655 [
    ⟨0, [⟨71,249⟩]⟩, ⟨0, [⟨76,248⟩]⟩,
    ⟨0, [⟨81,247⟩]⟩, ⟨0, [⟨87,245⟩]⟩,
    ⟨0, [⟨92,243⟩]⟩, ⟨0, [⟨98,241⟩]⟩,
    ⟨0, [⟨105,239⟩]⟩, ⟨0, [⟨111,236⟩]⟩,
    ⟨0, [⟨119,233⟩]⟩, ⟨0, [⟨126,229⟩]⟩,
    ⟨0, [⟨135,224⟩]⟩, ⟨0, [⟨145,217⟩]⟩,
    ⟨0, [⟨158,208⟩]⟩, ⟨0, []⟩,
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
theorem segment017_384 : Segment quarter 17 384 416 3304 :=
  Segment.checked 384 416 3304 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,22⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨75, [⟨0,86⟩]⟩,
    ⟨91, [⟨0,104⟩]⟩, ⟨105, [⟨0,119⟩]⟩,
    ⟨117, [⟨0,133⟩]⟩, ⟨127, [⟨0,145⟩]⟩,
    ⟨137, [⟨0,157⟩]⟩, ⟨147, [⟨0,167⟩]⟩,
    ⟨155, [⟨0,177⟩]⟩, ⟨163, [⟨0,187⟩]⟩,
    ⟨171, [⟨0,196⟩]⟩,
    ⟨178, [⟨0,205⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_416 : Segment quarter 17 416 448 17715 :=
  Segment.checked 416 448 17715 [
    ⟨185, [⟨0,213⟩]⟩, ⟨191, [⟨0,221⟩]⟩,
    ⟨197, [⟨0,228⟩]⟩, ⟨203, [⟨0,236⟩]⟩,
    ⟨209, [⟨0,243⟩]⟩, ⟨214, [⟨0,250⟩]⟩,
    ⟨219, [⟨0,257⟩]⟩, ⟨224, [⟨0,264⟩]⟩,
    ⟨228, [⟨0,270⟩]⟩, ⟨232, [⟨0,277⟩]⟩,
    ⟨236, [⟨0,283⟩]⟩, ⟨240, [⟨0,289⟩]⟩,
    ⟨243, [⟨0,295⟩]⟩, ⟨246, [⟨0,301⟩]⟩,
    ⟨249, [⟨0,306⟩]⟩, ⟨252, [⟨0,312⟩]⟩,
    ⟨254, [⟨0,318⟩]⟩, ⟨257, [⟨0,323⟩]⟩,
    ⟨259, [⟨0,328⟩]⟩, ⟨261, [⟨0,333⟩]⟩,
    ⟨262, [⟨0,339⟩]⟩, ⟨264, [⟨0,344⟩]⟩,
    ⟨265, [⟨0,349⟩]⟩, ⟨266, [⟨0,354⟩]⟩,
    ⟨267, [⟨0,358⟩]⟩, ⟨267, [⟨0,363⟩]⟩,
    ⟨267, [⟨0,368⟩]⟩, ⟨267, [⟨0,372⟩]⟩,
    ⟨267, [⟨0,377⟩]⟩, ⟨266, [⟨0,381⟩]⟩,
    ⟨266, [⟨0,385⟩]⟩,
    ⟨265, [⟨0,390⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_448 : Segment quarter 17 448 480 21219 :=
  Segment.checked 448 480 21219 [
    ⟨264, [⟨0,394⟩]⟩, ⟨262, [⟨0,384⟩, ⟨384,398⟩]⟩,
    ⟨261, [⟨0,384⟩, ⟨384,402⟩]⟩, ⟨259, [⟨0,384⟩, ⟨384,406⟩]⟩,
    ⟨257, [⟨0,384⟩, ⟨384,410⟩]⟩, ⟨255, [⟨0,384⟩, ⟨384,414⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨209, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨204, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨190, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨185, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨180, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨175, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨169, [⟨0,192⟩, ⟨192,479⟩]⟩,
    ⟨164, [⟨0,192⟩, ⟨192,481⟩]⟩, ⟨158, [⟨0,192⟩, ⟨192,484⟩]⟩,
    ⟨152, [⟨0,192⟩, ⟨192,485⟩]⟩,
    ⟨147, [⟨0,192⟩, ⟨192,487⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment017_480 : Segment quarter 17 480 512 17030 :=
  Segment.checked 480 512 17030 [
    ⟨141, [⟨0,192⟩, ⟨192,489⟩]⟩, ⟨135, [⟨0,192⟩, ⟨192,491⟩]⟩,
    ⟨129, [⟨0,192⟩, ⟨192,493⟩]⟩, ⟨122, [⟨0,192⟩, ⟨192,494⟩]⟩,
    ⟨116, [⟨0,384⟩, ⟨384,496⟩]⟩, ⟨110, [⟨0,497⟩]⟩,
    ⟨103, [⟨0,499⟩]⟩, ⟨96, [⟨0,500⟩]⟩,
    ⟨90, [⟨0,501⟩]⟩, ⟨83, [⟨0,502⟩]⟩,
    ⟨76, [⟨0,503⟩]⟩, ⟨69, [⟨14,504⟩]⟩,
    ⟨62, [⟨25,505⟩]⟩, ⟨55, [⟨29,506⟩]⟩,
    ⟨48, [⟨31,507⟩]⟩, ⟨40, [⟨33,508⟩]⟩,
    ⟨33, [⟨34,508⟩]⟩, ⟨25, [⟨35,509⟩]⟩,
    ⟨15, [⟨36,509⟩]⟩, ⟨0, [⟨37,510⟩]⟩,
    ⟨0, [⟨38,510⟩]⟩, ⟨0, [⟨39,510⟩]⟩,
    ⟨0, [⟨41,510⟩]⟩, ⟨0, [⟨43,510⟩]⟩,
    ⟨0, [⟨45,510⟩]⟩, ⟨0, [⟨48,510⟩]⟩,
    ⟨13, [⟨50,510⟩]⟩, ⟨22, [⟨53,509⟩]⟩,
    ⟨31, [⟨55,509⟩]⟩, ⟨38, [⟨58,509⟩]⟩,
    ⟨46, [⟨59,508⟩]⟩,
    ⟨53, [⟨61,507⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row017 : Segment quarter 17 0 512 147167 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment017_000 segment017_032) (Segment.join segment017_064 segment017_096)) (Segment.join (Segment.join segment017_128 segment017_160) (Segment.join segment017_192 segment017_224))) (Segment.join (Segment.join (Segment.join segment017_256 segment017_288) (Segment.join segment017_320 segment017_352)) (Segment.join (Segment.join segment017_384 segment017_416) (Segment.join segment017_448 segment017_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_000 : Segment quarter 18 0 32 20457 :=
  Segment.checked 0 32 20457 [
    ⟨64, [⟨0,26⟩, ⟨62,506⟩]⟩, ⟨71, [⟨0,37⟩, ⟨61,505⟩]⟩,
    ⟨78, [⟨0,48⟩, ⟨48,60⟩, ⟨60,504⟩]⟩, ⟨85, [⟨0,48⟩, ⟨48,72⟩, ⟨72,503⟩]⟩,
    ⟨92, [⟨0,72⟩, ⟨72,502⟩]⟩, ⟨98, [⟨0,48⟩, ⟨48,96⟩, ⟨96,501⟩]⟩,
    ⟨105, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨112, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨118, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨125, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨131, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨137, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨143, [⟨0,96⟩, ⟨96,491⟩]⟩, ⟨150, [⟨0,96⟩, ⟨96,489⟩]⟩,
    ⟨155, [⟨0,96⟩, ⟨96,384⟩, ⟨384,487⟩]⟩, ⟨161, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩,
    ⟨167, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩, ⟨173, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩,
    ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩, ⟨184, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨189, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨194, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨199, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨204, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨209, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,446⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_032 : Segment quarter 18 32 64 20889 :=
  Segment.checked 32 64 20889 [
    ⟨242, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨279, [⟨0,336⟩, ⟨336,368⟩]⟩, ⟨279, [⟨0,336⟩, ⟨336,363⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,359⟩]⟩, ⟨278, [⟨0,336⟩, ⟨336,354⟩]⟩,
    ⟨277, [⟨0,336⟩, ⟨336,350⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,345⟩]⟩,
    ⟨274, [⟨0,340⟩]⟩, ⟨272, [⟨0,335⟩]⟩,
    ⟨271, [⟨0,330⟩]⟩, ⟨269, [⟨0,325⟩]⟩,
    ⟨266, [⟨0,320⟩]⟩,
    ⟨264, [⟨0,315⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_064 : Segment quarter 18 64 96 11811 :=
  Segment.checked 64 96 11811 [
    ⟨261, [⟨0,310⟩]⟩, ⟨258, [⟨0,305⟩]⟩,
    ⟨255, [⟨0,299⟩]⟩, ⟨252, [⟨0,294⟩]⟩,
    ⟨248, [⟨0,288⟩]⟩, ⟨245, [⟨0,282⟩]⟩,
    ⟨241, [⟨0,277⟩]⟩, ⟨237, [⟨0,271⟩]⟩,
    ⟨232, [⟨0,265⟩]⟩, ⟨228, [⟨0,258⟩]⟩,
    ⟨223, [⟨0,252⟩]⟩, ⟨217, [⟨0,246⟩]⟩,
    ⟨212, [⟨0,239⟩]⟩, ⟨206, [⟨0,232⟩]⟩,
    ⟨201, [⟨0,225⟩]⟩, ⟨194, [⟨0,218⟩]⟩,
    ⟨188, [⟨0,210⟩]⟩, ⟨181, [⟨0,202⟩]⟩,
    ⟨174, [⟨0,194⟩]⟩, ⟨166, [⟨0,186⟩]⟩,
    ⟨158, [⟨0,177⟩]⟩, ⟨150, [⟨0,168⟩]⟩,
    ⟨141, [⟨0,158⟩]⟩, ⟨131, [⟨0,147⟩]⟩,
    ⟨121, [⟨0,136⟩]⟩, ⟨110, [⟨0,124⟩]⟩,
    ⟨97, [⟨0,110⟩]⟩, ⟨83, [⟨0,94⟩]⟩,
    ⟨66, [⟨0,75⟩]⟩, ⟨44, [⟨0,49⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_096 : Segment quarter 18 96 128 2547 :=
  Segment.checked 96 128 2547 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨205,254⟩]⟩,
    ⟨0, [⟨192,264⟩]⟩, ⟨0, [⟨182,272⟩]⟩,
    ⟨0, [⟨173,277⟩]⟩, ⟨0, [⟨166,282⟩]⟩,
    ⟨0, [⟨158,287⟩]⟩, ⟨0, [⟨151,290⟩]⟩,
    ⟨0, [⟨145,294⟩]⟩, ⟨0, [⟨139,297⟩]⟩,
    ⟨0, [⟨133,300⟩]⟩, ⟨0, [⟨127,302⟩]⟩,
    ⟨0, [⟨122,304⟩]⟩, ⟨0, [⟨116,306⟩]⟩,
    ⟨0, [⟨111,308⟩]⟩, ⟨0, [⟨106,310⟩]⟩,
    ⟨0, [⟨101,311⟩]⟩,
    ⟨0, [⟨96,312⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_128 : Segment quarter 18 128 160 8650 :=
  Segment.checked 128 160 8650 [
    ⟨0, [⟨91,314⟩]⟩, ⟨0, [⟨87,315⟩]⟩,
    ⟨0, [⟨82,315⟩]⟩, ⟨0, [⟨78,316⟩]⟩,
    ⟨0, [⟨74,317⟩]⟩, ⟨0, [⟨70,317⟩]⟩,
    ⟨0, [⟨66,317⟩]⟩, ⟨0, [⟨62,317⟩]⟩,
    ⟨0, [⟨58,317⟩]⟩, ⟨0, [⟨54,317⟩]⟩,
    ⟨0, [⟨50,317⟩]⟩, ⟨0, [⟨47,316⟩]⟩,
    ⟨0, [⟨43,316⟩]⟩, ⟨0, [⟨40,315⟩]⟩,
    ⟨0, [⟨37,314⟩]⟩, ⟨0, [⟨34,313⟩]⟩,
    ⟨0, [⟨31,312⟩]⟩, ⟨0, [⟨28,311⟩]⟩,
    ⟨0, [⟨25,310⟩]⟩, ⟨0, [⟨23,309⟩]⟩,
    ⟨0, [⟨20,307⟩]⟩, ⟨0, [⟨18,306⟩]⟩,
    ⟨0, [⟨16,304⟩]⟩, ⟨0, [⟨14,302⟩]⟩,
    ⟨0, [⟨12,300⟩]⟩, ⟨0, [⟨11,298⟩]⟩,
    ⟨0, [⟨10,296⟩]⟩, ⟨0, [⟨9,294⟩]⟩,
    ⟨0, [⟨9,291⟩]⟩, ⟨0, [⟨8,289⟩]⟩,
    ⟨0, [⟨8,286⟩]⟩,
    ⟨21, [⟨8,284⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_160 : Segment quarter 18 160 192 10211 :=
  Segment.checked 160 192 10211 [
    ⟨43, [⟨8,281⟩]⟩, ⟨57, [⟨8,278⟩]⟩,
    ⟨68, [⟨8,275⟩]⟩, ⟨77, [⟨7,271⟩]⟩,
    ⟨85, [⟨6,268⟩]⟩, ⟨92, [⟨2,265⟩]⟩,
    ⟨98, [⟨0,261⟩]⟩, ⟨103, [⟨0,257⟩]⟩,
    ⟨108, [⟨0,253⟩]⟩, ⟨112, [⟨0,249⟩]⟩,
    ⟨116, [⟨0,245⟩]⟩, ⟨119, [⟨0,241⟩]⟩,
    ⟨122, [⟨0,237⟩]⟩, ⟨124, [⟨0,232⟩]⟩,
    ⟨126, [⟨0,227⟩]⟩, ⟨128, [⟨0,222⟩]⟩,
    ⟨129, [⟨0,217⟩]⟩, ⟨130, [⟨0,212⟩]⟩,
    ⟨131, [⟨0,207⟩]⟩, ⟨130, [⟨0,201⟩]⟩,
    ⟨130, [⟨0,195⟩]⟩, ⟨129, [⟨0,189⟩]⟩,
    ⟨127, [⟨0,183⟩]⟩, ⟨125, [⟨0,176⟩]⟩,
    ⟨123, [⟨0,170⟩]⟩, ⟨120, [⟨0,162⟩]⟩,
    ⟨116, [⟨0,155⟩]⟩, ⟨112, [⟨0,147⟩]⟩,
    ⟨108, [⟨0,139⟩]⟩, ⟨102, [⟨0,130⟩]⟩,
    ⟨96, [⟨0,120⟩]⟩,
    ⟨89, [⟨0,110⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_192 : Segment quarter 18 192 224 588 :=
  Segment.checked 192 224 588 [
    ⟨81, [⟨0,98⟩]⟩, ⟨72, [⟨0,85⟩]⟩,
    ⟨60, [⟨0,70⟩]⟩, ⟨45, [⟨0,50⟩]⟩,
    ⟨17, [⟨0,10⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment018_224 : Segment quarter 18 224 256 0 :=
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
theorem segment018_256 : Segment quarter 18 256 288 0 :=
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
theorem segment018_288 : Segment quarter 18 288 320 4015 :=
  Segment.checked 288 320 4015 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨36, [⟨0,35⟩]⟩,
    ⟨50, [⟨0,56⟩]⟩, ⟨60, [⟨0,71⟩]⟩,
    ⟨69, [⟨0,83⟩]⟩, ⟨75, [⟨0,94⟩]⟩,
    ⟨81, [⟨0,104⟩]⟩, ⟨86, [⟨0,112⟩]⟩,
    ⟨89, [⟨0,120⟩]⟩, ⟨93, [⟨0,128⟩]⟩,
    ⟨95, [⟨0,135⟩]⟩, ⟨97, [⟨0,142⟩]⟩,
    ⟨98, [⟨0,148⟩]⟩, ⟨99, [⟨0,154⟩]⟩,
    ⟨99, [⟨0,160⟩]⟩, ⟨98, [⟨0,165⟩]⟩,
    ⟨97, [⟨0,170⟩]⟩, ⟨95, [⟨0,175⟩]⟩,
    ⟨92, [⟨0,180⟩]⟩,
    ⟨89, [⟨0,185⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_320 : Segment quarter 18 320 352 7066 :=
  Segment.checked 320 352 7066 [
    ⟨86, [⟨0,189⟩]⟩, ⟨82, [⟨4,193⟩]⟩,
    ⟨77, [⟨7,197⟩]⟩, ⟨71, [⟨9,201⟩]⟩,
    ⟨64, [⟨9,205⟩]⟩, ⟨55, [⟨10,208⟩]⟩,
    ⟨44, [⟨10,212⟩]⟩, ⟨27, [⟨10,215⟩]⟩,
    ⟨0, [⟨10,218⟩]⟩, ⟨0, [⟨10,221⟩]⟩,
    ⟨0, [⟨10,224⟩]⟩, ⟨0, [⟨10,226⟩]⟩,
    ⟨0, [⟨11,229⟩]⟩, ⟨0, [⟨12,231⟩]⟩,
    ⟨0, [⟨13,233⟩]⟩, ⟨0, [⟨15,235⟩]⟩,
    ⟨0, [⟨17,237⟩]⟩, ⟨0, [⟨19,239⟩]⟩,
    ⟨0, [⟨22,240⟩]⟩, ⟨0, [⟨24,242⟩]⟩,
    ⟨0, [⟨27,243⟩]⟩, ⟨0, [⟨30,244⟩]⟩,
    ⟨0, [⟨33,245⟩]⟩, ⟨0, [⟨37,246⟩]⟩,
    ⟨0, [⟨40,247⟩]⟩, ⟨0, [⟨44,248⟩]⟩,
    ⟨0, [⟨48,248⟩]⟩, ⟨0, [⟨52,248⟩]⟩,
    ⟨0, [⟨56,248⟩]⟩, ⟨0, [⟨61,248⟩]⟩,
    ⟨0, [⟨65,248⟩]⟩,
    ⟨0, [⟨70,247⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_352 : Segment quarter 18 352 384 1471 :=
  Segment.checked 352 384 1471 [
    ⟨0, [⟨75,246⟩]⟩, ⟨0, [⟨80,245⟩]⟩,
    ⟨0, [⟨85,243⟩]⟩, ⟨0, [⟨91,242⟩]⟩,
    ⟨0, [⟨97,240⟩]⟩, ⟨0, [⟨103,237⟩]⟩,
    ⟨0, [⟨110,234⟩]⟩, ⟨0, [⟨117,231⟩]⟩,
    ⟨0, [⟨125,227⟩]⟩, ⟨0, [⟨134,222⟩]⟩,
    ⟨0, [⟨144,216⟩]⟩, ⟨0, [⟨157,206⟩]⟩,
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
theorem segment018_384 : Segment quarter 18 384 416 3462 :=
  Segment.checked 384 416 3462 [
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
    ⟨64, [⟨0,73⟩]⟩, ⟨82, [⟨0,94⟩]⟩,
    ⟨97, [⟨0,110⟩]⟩, ⟨110, [⟨0,125⟩]⟩,
    ⟨121, [⟨0,138⟩]⟩, ⟨132, [⟨0,150⟩]⟩,
    ⟨141, [⟨0,161⟩]⟩, ⟨150, [⟨0,172⟩]⟩,
    ⟨159, [⟨0,181⟩]⟩, ⟨166, [⟨0,191⟩]⟩,
    ⟨174, [⟨0,200⟩]⟩,
    ⟨181, [⟨0,208⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_416 : Segment quarter 18 416 448 17817 :=
  Segment.checked 416 448 17817 [
    ⟨188, [⟨0,216⟩]⟩, ⟨194, [⟨0,224⟩]⟩,
    ⟨200, [⟨0,232⟩]⟩, ⟨205, [⟨0,239⟩]⟩,
    ⟨211, [⟨0,246⟩]⟩, ⟨216, [⟨0,253⟩]⟩,
    ⟨221, [⟨0,260⟩]⟩, ⟨225, [⟨0,266⟩]⟩,
    ⟨230, [⟨0,273⟩]⟩, ⟨234, [⟨0,279⟩]⟩,
    ⟨237, [⟨0,285⟩]⟩, ⟨241, [⟨0,291⟩]⟩,
    ⟨244, [⟨0,297⟩]⟩, ⟨247, [⟨0,303⟩]⟩,
    ⟨250, [⟨0,309⟩]⟩, ⟨253, [⟨0,314⟩]⟩,
    ⟨255, [⟨0,320⟩]⟩, ⟨257, [⟨0,325⟩]⟩,
    ⟨259, [⟨0,331⟩]⟩, ⟨261, [⟨0,336⟩]⟩,
    ⟨263, [⟨0,341⟩]⟩, ⟨264, [⟨0,346⟩]⟩,
    ⟨265, [⟨0,351⟩]⟩, ⟨266, [⟨0,356⟩]⟩,
    ⟨266, [⟨0,360⟩]⟩, ⟨267, [⟨0,365⟩]⟩,
    ⟨267, [⟨0,370⟩]⟩, ⟨267, [⟨0,374⟩]⟩,
    ⟨266, [⟨0,379⟩]⟩, ⟨266, [⟨0,383⟩]⟩,
    ⟨265, [⟨0,387⟩]⟩,
    ⟨264, [⟨0,392⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_448 : Segment quarter 18 448 480 21193 :=
  Segment.checked 448 480 21193 [
    ⟨263, [⟨0,396⟩]⟩, ⟨261, [⟨0,396⟩, ⟨396,400⟩]⟩,
    ⟨260, [⟨0,384⟩, ⟨384,404⟩]⟩, ⟨258, [⟨0,384⟩, ⟨384,408⟩]⟩,
    ⟨256, [⟨0,384⟩, ⟨384,412⟩]⟩, ⟨254, [⟨0,384⟩, ⟨384,415⟩]⟩,
    ⟨252, [⟨0,384⟩, ⟨384,419⟩]⟩, ⟨249, [⟨0,384⟩, ⟨384,423⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨202, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨197, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨187, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨182, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨177, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨172, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨166, [⟨0,192⟩, ⟨192,480⟩]⟩,
    ⟨161, [⟨0,192⟩, ⟨192,482⟩]⟩, ⟨155, [⟨0,192⟩, ⟨192,484⟩]⟩,
    ⟨149, [⟨0,192⟩, ⟨192,486⟩]⟩,
    ⟨143, [⟨0,192⟩, ⟨192,488⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment018_480 : Segment quarter 18 480 512 16969 :=
  Segment.checked 480 512 16969 [
    ⟨137, [⟨0,192⟩, ⟨192,490⟩]⟩, ⟨131, [⟨0,384⟩, ⟨384,492⟩]⟩,
    ⟨125, [⟨0,384⟩, ⟨384,493⟩]⟩, ⟨119, [⟨0,495⟩]⟩,
    ⟨112, [⟨0,496⟩]⟩, ⟨106, [⟨0,498⟩]⟩,
    ⟨99, [⟨0,499⟩]⟩, ⟨93, [⟨0,501⟩]⟩,
    ⟨86, [⟨0,502⟩]⟩, ⟨79, [⟨0,503⟩]⟩,
    ⟨72, [⟨0,504⟩]⟩, ⟨65, [⟨21,505⟩]⟩,
    ⟨58, [⟨27,506⟩]⟩, ⟨51, [⟨30,507⟩]⟩,
    ⟨44, [⟨32,507⟩]⟩, ⟨36, [⟨33,508⟩]⟩,
    ⟨28, [⟨34,509⟩]⟩, ⟨19, [⟨35,509⟩]⟩,
    ⟨7, [⟨36,509⟩]⟩, ⟨0, [⟨37,510⟩]⟩,
    ⟨0, [⟨38,510⟩]⟩, ⟨0, [⟨40,510⟩]⟩,
    ⟨0, [⟨42,510⟩]⟩, ⟨0, [⟨44,510⟩]⟩,
    ⟨0, [⟨47,510⟩]⟩, ⟨3, [⟨49,510⟩]⟩,
    ⟨17, [⟨52,509⟩]⟩, ⟨26, [⟨54,509⟩]⟩,
    ⟨34, [⟨57,509⟩]⟩, ⟨42, [⟨59,508⟩]⟩,
    ⟨50, [⟨61,507⟩]⟩,
    ⟨57, [⟨0,11⟩, ⟨62,507⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row018 : Segment quarter 18 0 512 147146 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment018_000 segment018_032) (Segment.join segment018_064 segment018_096)) (Segment.join (Segment.join segment018_128 segment018_160) (Segment.join segment018_192 segment018_224))) (Segment.join (Segment.join (Segment.join segment018_256 segment018_288) (Segment.join segment018_320 segment018_352)) (Segment.join (Segment.join segment018_384 segment018_416) (Segment.join segment018_448 segment018_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_000 : Segment quarter 19 0 32 20531 :=
  Segment.checked 0 32 20531 [
    ⟨68, [⟨0,32⟩, ⟨62,506⟩]⟩, ⟨75, [⟨0,43⟩, ⟨61,505⟩]⟩,
    ⟨82, [⟨0,48⟩, ⟨48,60⟩, ⟨60,96⟩, ⟨96,504⟩]⟩, ⟨88, [⟨0,48⟩, ⟨48,72⟩, ⟨72,503⟩]⟩,
    ⟨95, [⟨0,48⟩, ⟨48,96⟩, ⟨96,502⟩]⟩, ⟨102, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨109, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨115, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨128, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨134, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨140, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨147, [⟨0,96⟩, ⟨96,490⟩]⟩, ⟨153, [⟨0,96⟩, ⟨96,384⟩, ⟨384,488⟩]⟩,
    ⟨159, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩, ⟨164, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩,
    ⟨170, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩, ⟨176, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩,
    ⟨181, [⟨0,192⟩, ⟨192,478⟩]⟩, ⟨187, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,474⟩]⟩, ⟨197, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨202, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨207, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,444⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_032 : Segment quarter 19 32 64 20845 :=
  Segment.checked 32 64 20845 [
    ⟨244, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,383⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,379⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,366⟩]⟩, ⟨279, [⟨0,336⟩, ⟨336,361⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,357⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,352⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,347⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,343⟩]⟩,
    ⟨273, [⟨0,338⟩]⟩, ⟨272, [⟨0,333⟩]⟩,
    ⟨270, [⟨0,328⟩]⟩, ⟨268, [⟨0,323⟩]⟩,
    ⟨265, [⟨0,318⟩]⟩,
    ⟨263, [⟨0,313⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_064 : Segment quarter 19 64 96 11592 :=
  Segment.checked 64 96 11592 [
    ⟨260, [⟨0,308⟩]⟩, ⟨257, [⟨0,302⟩]⟩,
    ⟨254, [⟨0,297⟩]⟩, ⟨251, [⟨0,291⟩]⟩,
    ⟨247, [⟨0,286⟩]⟩, ⟨243, [⟨0,280⟩]⟩,
    ⟨239, [⟨0,274⟩]⟩, ⟨235, [⟨0,268⟩]⟩,
    ⟨230, [⟨0,262⟩]⟩, ⟨226, [⟨0,256⟩]⟩,
    ⟨221, [⟨0,249⟩]⟩, ⟨215, [⟨0,243⟩]⟩,
    ⟨210, [⟨0,236⟩]⟩, ⟨204, [⟨0,229⟩]⟩,
    ⟨198, [⟨0,222⟩]⟩, ⟨192, [⟨0,215⟩]⟩,
    ⟨185, [⟨0,207⟩]⟩, ⟨178, [⟨0,199⟩]⟩,
    ⟨171, [⟨0,191⟩]⟩, ⟨163, [⟨0,182⟩]⟩,
    ⟨155, [⟨0,173⟩]⟩, ⟨146, [⟨0,164⟩]⟩,
    ⟨137, [⟨0,154⟩]⟩, ⟨127, [⟨0,143⟩]⟩,
    ⟨116, [⟨0,131⟩]⟩, ⟨105, [⟨0,118⟩]⟩,
    ⟨92, [⟨0,104⟩]⟩, ⟨77, [⟨0,87⟩]⟩,
    ⟨58, [⟨0,66⟩]⟩, ⟨30, [⟨0,33⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_096 : Segment quarter 19 96 128 2773 :=
  Segment.checked 96 128 2773 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨206,255⟩]⟩, ⟨0, [⟨193,265⟩]⟩,
    ⟨0, [⟨183,273⟩]⟩, ⟨0, [⟨175,279⟩]⟩,
    ⟨0, [⟨167,284⟩]⟩, ⟨0, [⟨160,288⟩]⟩,
    ⟨0, [⟨153,292⟩]⟩, ⟨0, [⟨146,295⟩]⟩,
    ⟨0, [⟨140,298⟩]⟩, ⟨0, [⟨134,301⟩]⟩,
    ⟨0, [⟨128,303⟩]⟩, ⟨0, [⟨123,306⟩]⟩,
    ⟨0, [⟨117,308⟩]⟩, ⟨0, [⟨112,309⟩]⟩,
    ⟨0, [⟨107,311⟩]⟩, ⟨0, [⟨102,313⟩]⟩,
    ⟨0, [⟨97,314⟩]⟩,
    ⟨0, [⟨93,315⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_128 : Segment quarter 19 128 160 8762 :=
  Segment.checked 128 160 8762 [
    ⟨0, [⟨88,316⟩]⟩, ⟨0, [⟨84,317⟩]⟩,
    ⟨0, [⟨79,318⟩]⟩, ⟨0, [⟨75,318⟩]⟩,
    ⟨0, [⟨71,319⟩]⟩, ⟨0, [⟨67,319⟩]⟩,
    ⟨0, [⟨63,319⟩]⟩, ⟨0, [⟨59,319⟩]⟩,
    ⟨0, [⟨55,319⟩]⟩, ⟨0, [⟨51,319⟩]⟩,
    ⟨0, [⟨48,318⟩]⟩, ⟨0, [⟨44,318⟩]⟩,
    ⟨0, [⟨41,317⟩]⟩, ⟨0, [⟨38,316⟩]⟩,
    ⟨0, [⟨35,315⟩]⟩, ⟨0, [⟨32,314⟩]⟩,
    ⟨0, [⟨29,313⟩]⟩, ⟨0, [⟨26,312⟩]⟩,
    ⟨0, [⟨23,311⟩]⟩, ⟨0, [⟨21,309⟩]⟩,
    ⟨0, [⟨19,308⟩]⟩, ⟨0, [⟨16,306⟩]⟩,
    ⟨0, [⟨14,304⟩]⟩, ⟨0, [⟨13,303⟩]⟩,
    ⟨0, [⟨11,301⟩]⟩, ⟨0, [⟨10,298⟩]⟩,
    ⟨0, [⟨9,296⟩]⟩, ⟨0, [⟨9,294⟩]⟩,
    ⟨0, [⟨8,292⟩]⟩, ⟨0, [⟨8,289⟩]⟩,
    ⟨0, [⟨8,286⟩]⟩,
    ⟨38, [⟨8,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_160 : Segment quarter 19 160 192 10222 :=
  Segment.checked 160 192 10222 [
    ⟨53, [⟨8,280⟩]⟩, ⟨65, [⟨8,277⟩]⟩,
    ⟨75, [⟨7,274⟩]⟩, ⟨83, [⟨6,271⟩]⟩,
    ⟨90, [⟨4,268⟩]⟩, ⟨96, [⟨0,264⟩]⟩,
    ⟨102, [⟨0,260⟩]⟩, ⟨107, [⟨0,256⟩]⟩,
    ⟨111, [⟨0,253⟩]⟩, ⟨115, [⟨0,249⟩]⟩,
    ⟨118, [⟨0,244⟩]⟩, ⟨121, [⟨0,240⟩]⟩,
    ⟨124, [⟨0,235⟩]⟩, ⟨126, [⟨0,231⟩]⟩,
    ⟨128, [⟨0,226⟩]⟩, ⟨129, [⟨0,221⟩]⟩,
    ⟨131, [⟨0,216⟩]⟩, ⟨131, [⟨0,211⟩]⟩,
    ⟨131, [⟨0,205⟩]⟩, ⟨131, [⟨0,199⟩]⟩,
    ⟨130, [⟨0,193⟩]⟩, ⟨129, [⟨0,187⟩]⟩,
    ⟨127, [⟨0,181⟩]⟩, ⟨125, [⟨0,174⟩]⟩,
    ⟨122, [⟨0,167⟩]⟩, ⟨119, [⟨0,160⟩]⟩,
    ⟨115, [⟨0,152⟩]⟩, ⟨111, [⟨0,144⟩]⟩,
    ⟨106, [⟨0,136⟩]⟩, ⟨101, [⟨0,126⟩]⟩,
    ⟨94, [⟨0,116⟩]⟩,
    ⟨87, [⟨0,106⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_192 : Segment quarter 19 192 224 511 :=
  Segment.checked 192 224 511 [
    ⟨78, [⟨0,93⟩]⟩, ⟨68, [⟨0,79⟩]⟩,
    ⟨55, [⟨0,63⟩]⟩, ⟨36, [⟨0,39⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment019_224 : Segment quarter 19 224 256 0 :=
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
theorem segment019_256 : Segment quarter 19 256 288 0 :=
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
theorem segment019_288 : Segment quarter 19 288 320 4108 :=
  Segment.checked 288 320 4108 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨22, [⟨0,10⟩]⟩, ⟨42, [⟨0,45⟩]⟩,
    ⟨54, [⟨0,62⟩]⟩, ⟨64, [⟨0,76⟩]⟩,
    ⟨71, [⟨0,87⟩]⟩, ⟨77, [⟨0,98⟩]⟩,
    ⟨82, [⟨0,107⟩]⟩, ⟨87, [⟨0,115⟩]⟩,
    ⟨90, [⟨0,123⟩]⟩, ⟨93, [⟨0,130⟩]⟩,
    ⟨95, [⟨0,137⟩]⟩, ⟨97, [⟨0,144⟩]⟩,
    ⟨98, [⟨0,150⟩]⟩, ⟨98, [⟨0,155⟩]⟩,
    ⟨98, [⟨0,161⟩]⟩, ⟨96, [⟨0,166⟩]⟩,
    ⟨95, [⟨0,171⟩]⟩, ⟨93, [⟨0,176⟩]⟩,
    ⟨90, [⟨0,181⟩]⟩,
    ⟨87, [⟨0,185⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_320 : Segment quarter 19 320 352 6926 :=
  Segment.checked 320 352 6926 [
    ⟨83, [⟨2,190⟩]⟩, ⟨78, [⟨7,194⟩]⟩,
    ⟨72, [⟨8,198⟩]⟩, ⟨66, [⟨9,202⟩]⟩,
    ⟨58, [⟨10,205⟩]⟩, ⟨48, [⟨10,209⟩]⟩,
    ⟨34, [⟨10,212⟩]⟩, ⟨0, [⟨10,215⟩]⟩,
    ⟨0, [⟨10,218⟩]⟩, ⟨0, [⟨10,221⟩]⟩,
    ⟨0, [⟨10,224⟩]⟩, ⟨0, [⟨11,226⟩]⟩,
    ⟨0, [⟨12,228⟩]⟩, ⟨0, [⟨13,231⟩]⟩,
    ⟨0, [⟨14,233⟩]⟩, ⟨0, [⟨16,235⟩]⟩,
    ⟨0, [⟨18,236⟩]⟩, ⟨0, [⟨21,238⟩]⟩,
    ⟨0, [⟨23,240⟩]⟩, ⟨0, [⟨26,241⟩]⟩,
    ⟨0, [⟨29,242⟩]⟩, ⟨0, [⟨32,243⟩]⟩,
    ⟨0, [⟨36,244⟩]⟩, ⟨0, [⟨39,245⟩]⟩,
    ⟨0, [⟨43,246⟩]⟩, ⟨0, [⟨47,246⟩]⟩,
    ⟨0, [⟨51,246⟩]⟩, ⟨0, [⟨55,246⟩]⟩,
    ⟨0, [⟨59,246⟩]⟩, ⟨0, [⟨64,246⟩]⟩,
    ⟨0, [⟨69,245⟩]⟩,
    ⟨0, [⟨74,244⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_352 : Segment quarter 19 352 384 1293 :=
  Segment.checked 352 384 1293 [
    ⟨0, [⟨79,243⟩]⟩, ⟨0, [⟨84,242⟩]⟩,
    ⟨0, [⟨90,240⟩]⟩, ⟨0, [⟨96,238⟩]⟩,
    ⟨0, [⟨102,236⟩]⟩, ⟨0, [⟨109,233⟩]⟩,
    ⟨0, [⟨116,229⟩]⟩, ⟨0, [⟨124,225⟩]⟩,
    ⟨0, [⟨133,220⟩]⟩, ⟨0, [⟨143,214⟩]⟩,
    ⟨0, [⟨156,205⟩]⟩, ⟨0, []⟩,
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
theorem segment019_384 : Segment quarter 19 384 416 3599 :=
  Segment.checked 384 416 3599 [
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
    ⟨102, [⟨0,117⟩]⟩, ⟨114, [⟨0,131⟩]⟩,
    ⟨125, [⟨0,143⟩]⟩, ⟨136, [⟨0,155⟩]⟩,
    ⟨145, [⟨0,166⟩]⟩, ⟨154, [⟨0,176⟩]⟩,
    ⟨162, [⟨0,185⟩]⟩, ⟨169, [⟨0,194⟩]⟩,
    ⟨177, [⟨0,203⟩]⟩,
    ⟨184, [⟨0,211⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_416 : Segment quarter 19 416 448 17921 :=
  Segment.checked 416 448 17921 [
    ⟨190, [⟨0,219⟩]⟩, ⟨196, [⟨0,227⟩]⟩,
    ⟨202, [⟨0,235⟩]⟩, ⟨208, [⟨0,242⟩]⟩,
    ⟨213, [⟨0,249⟩]⟩, ⟨218, [⟨0,256⟩]⟩,
    ⟨223, [⟨0,263⟩]⟩, ⟨227, [⟨0,269⟩]⟩,
    ⟨231, [⟨0,276⟩]⟩, ⟨235, [⟨0,282⟩]⟩,
    ⟨239, [⟨0,288⟩]⟩, ⟨242, [⟨0,294⟩]⟩,
    ⟨245, [⟨0,300⟩]⟩, ⟨248, [⟨0,306⟩]⟩,
    ⟨251, [⟨0,311⟩]⟩, ⟨254, [⟨0,317⟩]⟩,
    ⟨256, [⟨0,322⟩]⟩, ⟨258, [⟨0,328⟩]⟩,
    ⟨260, [⟨0,333⟩]⟩, ⟨261, [⟨0,338⟩]⟩,
    ⟨263, [⟨0,343⟩]⟩, ⟨264, [⟨0,348⟩]⟩,
    ⟨265, [⟨0,353⟩]⟩, ⟨266, [⟨0,358⟩]⟩,
    ⟨266, [⟨0,363⟩]⟩, ⟨267, [⟨0,367⟩]⟩,
    ⟨266, [⟨0,372⟩]⟩, ⟨266, [⟨0,376⟩]⟩,
    ⟨266, [⟨0,381⟩]⟩, ⟨265, [⟨0,385⟩]⟩,
    ⟨264, [⟨0,389⟩]⟩,
    ⟨263, [⟨0,393⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_448 : Segment quarter 19 448 480 21164 :=
  Segment.checked 448 480 21164 [
    ⟨262, [⟨0,398⟩]⟩, ⟨260, [⟨0,396⟩, ⟨396,402⟩]⟩,
    ⟨258, [⟨0,396⟩, ⟨396,406⟩]⟩, ⟨257, [⟨0,384⟩, ⟨384,409⟩]⟩,
    ⟨255, [⟨0,384⟩, ⟨384,413⟩]⟩, ⟨252, [⟨0,384⟩, ⟨384,417⟩]⟩,
    ⟨250, [⟨0,384⟩, ⟨384,421⟩]⟩, ⟨247, [⟨0,384⟩, ⟨384,424⟩]⟩,
    ⟨245, [⟨0,384⟩, ⟨384,428⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨204, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨199, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨194, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨189, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨184, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨179, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨174, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨169, [⟨0,192⟩, ⟨192,479⟩]⟩, ⟨163, [⟨0,192⟩, ⟨192,481⟩]⟩,
    ⟨158, [⟨0,192⟩, ⟨192,483⟩]⟩, ⟨152, [⟨0,192⟩, ⟨192,485⟩]⟩,
    ⟨146, [⟨0,192⟩, ⟨192,487⟩]⟩,
    ⟨140, [⟨0,384⟩, ⟨384,489⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment019_480 : Segment quarter 19 480 512 16903 :=
  Segment.checked 480 512 16903 [
    ⟨134, [⟨0,384⟩, ⟨384,491⟩]⟩, ⟨128, [⟨0,492⟩]⟩,
    ⟨122, [⟨0,494⟩]⟩, ⟨115, [⟨0,496⟩]⟩,
    ⟨109, [⟨0,497⟩]⟩, ⟨102, [⟨0,498⟩]⟩,
    ⟨96, [⟨0,500⟩]⟩, ⟨89, [⟨0,501⟩]⟩,
    ⟨82, [⟨0,502⟩]⟩, ⟨75, [⟨0,503⟩]⟩,
    ⟨68, [⟨16,504⟩]⟩, ⟨61, [⟨24,505⟩]⟩,
    ⟨54, [⟨28,506⟩]⟩, ⟨47, [⟨30,507⟩]⟩,
    ⟨39, [⟨32,507⟩]⟩, ⟨31, [⟨33,508⟩]⟩,
    ⟨23, [⟨34,509⟩]⟩, ⟨12, [⟨35,509⟩]⟩,
    ⟨0, [⟨35,510⟩]⟩, ⟨0, [⟨37,510⟩]⟩,
    ⟨0, [⟨38,510⟩]⟩, ⟨0, [⟨40,510⟩]⟩,
    ⟨0, [⟨43,510⟩]⟩, ⟨0, [⟨45,510⟩]⟩,
    ⟨0, [⟨48,510⟩]⟩, ⟨11, [⟨51,510⟩]⟩,
    ⟨22, [⟨53,509⟩]⟩, ⟨30, [⟨56,509⟩]⟩,
    ⟨38, [⟨58,508⟩]⟩, ⟨46, [⟨60,508⟩]⟩,
    ⟨53, [⟨62,507⟩]⟩,
    ⟨60, [⟨0,20⟩, ⟨62,506⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row019 : Segment quarter 19 0 512 147150 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment019_000 segment019_032) (Segment.join segment019_064 segment019_096)) (Segment.join (Segment.join segment019_128 segment019_160) (Segment.join segment019_192 segment019_224))) (Segment.join (Segment.join (Segment.join segment019_256 segment019_288) (Segment.join segment019_320 segment019_352)) (Segment.join (Segment.join segment019_384 segment019_416) (Segment.join segment019_448 segment019_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_000 : Segment quarter 20 0 32 20602 :=
  Segment.checked 0 32 20602 [
    ⟨71, [⟨0,38⟩, ⟨63,505⟩]⟩, ⟨78, [⟨0,51⟩, ⟨59,96⟩, ⟨96,504⟩]⟩,
    ⟨85, [⟨0,48⟩, ⟨48,72⟩, ⟨72,503⟩]⟩, ⟨92, [⟨0,72⟩, ⟨72,502⟩]⟩,
    ⟨99, [⟨0,48⟩, ⟨48,96⟩, ⟨96,501⟩]⟩, ⟨105, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨112, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨118, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨125, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨131, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨138, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨144, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨150, [⟨0,96⟩, ⟨96,486⟩, ⟨486,489⟩]⟩, ⟨156, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩,
    ⟨162, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩, ⟨167, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩,
    ⟨173, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩, ⟨179, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩,
    ⟨184, [⟨0,192⟩, ⟨192,477⟩]⟩, ⟨189, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨205, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨209, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,443⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_032 : Segment quarter 20 32 64 20793 :=
  Segment.checked 32 64 20793 [
    ⟨246, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,385⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,381⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨279, [⟨0,336⟩, ⟨336,359⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,354⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,350⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,345⟩]⟩, ⟨275, [⟨0,336⟩, ⟨336,340⟩]⟩,
    ⟨273, [⟨0,336⟩]⟩, ⟨271, [⟨0,331⟩]⟩,
    ⟨269, [⟨0,326⟩]⟩, ⟨267, [⟨0,321⟩]⟩,
    ⟨265, [⟨0,315⟩]⟩,
    ⟨262, [⟨0,310⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_064 : Segment quarter 20 64 96 11323 :=
  Segment.checked 64 96 11323 [
    ⟨259, [⟨0,305⟩]⟩, ⟨256, [⟨0,300⟩]⟩,
    ⟨253, [⟨0,294⟩]⟩, ⟨249, [⟨0,289⟩]⟩,
    ⟨246, [⟨0,283⟩]⟩, ⟨242, [⟨0,277⟩]⟩,
    ⟨237, [⟨0,271⟩]⟩, ⟨233, [⟨0,265⟩]⟩,
    ⟨228, [⟨0,259⟩]⟩, ⟨224, [⟨0,253⟩]⟩,
    ⟨218, [⟨0,246⟩]⟩, ⟨213, [⟨0,240⟩]⟩,
    ⟨207, [⟨0,233⟩]⟩, ⟨202, [⟨0,226⟩]⟩,
    ⟨195, [⟨0,219⟩]⟩, ⟨189, [⟨0,211⟩]⟩,
    ⟨182, [⟨0,204⟩]⟩, ⟨175, [⟨0,196⟩]⟩,
    ⟨168, [⟨0,187⟩]⟩, ⟨160, [⟨0,178⟩]⟩,
    ⟨151, [⟨0,169⟩]⟩, ⟨142, [⟨0,160⟩]⟩,
    ⟨133, [⟨0,149⟩]⟩, ⟨123, [⟨0,138⟩]⟩,
    ⟨112, [⟨0,126⟩]⟩, ⟨100, [⟨0,112⟩]⟩,
    ⟨86, [⟨0,97⟩]⟩, ⟨70, [⟨0,79⟩]⟩,
    ⟨49, [⟨0,55⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_096 : Segment quarter 20 96 128 2999 :=
  Segment.checked 96 128 2999 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨207,256⟩]⟩,
    ⟨0, [⟨195,267⟩]⟩, ⟨0, [⟨185,274⟩]⟩,
    ⟨0, [⟨176,280⟩]⟩, ⟨0, [⟨168,285⟩]⟩,
    ⟨0, [⟨161,289⟩]⟩, ⟨0, [⟨154,293⟩]⟩,
    ⟨0, [⟨147,296⟩]⟩, ⟨0, [⟨141,299⟩]⟩,
    ⟨0, [⟨135,302⟩]⟩, ⟨0, [⟨130,305⟩]⟩,
    ⟨0, [⟨124,307⟩]⟩, ⟨0, [⟨119,309⟩]⟩,
    ⟨0, [⟨114,311⟩]⟩, ⟨0, [⟨108,312⟩]⟩,
    ⟨0, [⟨103,314⟩]⟩, ⟨0, [⟨99,315⟩]⟩,
    ⟨0, [⟨94,316⟩]⟩,
    ⟨0, [⟨89,318⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_128 : Segment quarter 20 128 160 8893 :=
  Segment.checked 128 160 8893 [
    ⟨0, [⟨85,318⟩]⟩, ⟨0, [⟨80,319⟩]⟩,
    ⟨0, [⟨76,320⟩]⟩, ⟨0, [⟨72,320⟩]⟩,
    ⟨0, [⟨68,321⟩]⟩, ⟨0, [⟨64,321⟩]⟩,
    ⟨0, [⟨60,321⟩]⟩, ⟨0, [⟨56,321⟩]⟩,
    ⟨0, [⟨52,320⟩]⟩, ⟨0, [⟨49,320⟩]⟩,
    ⟨0, [⟨45,320⟩]⟩, ⟨0, [⟨42,319⟩]⟩,
    ⟨0, [⟨39,318⟩]⟩, ⟨0, [⟨36,317⟩]⟩,
    ⟨0, [⟨33,316⟩]⟩, ⟨0, [⟨30,315⟩]⟩,
    ⟨0, [⟨27,314⟩]⟩, ⟨0, [⟨24,313⟩]⟩,
    ⟨0, [⟨22,312⟩]⟩, ⟨0, [⟨19,310⟩]⟩,
    ⟨0, [⟨17,308⟩]⟩, ⟨0, [⟨15,307⟩]⟩,
    ⟨0, [⟨13,305⟩]⟩, ⟨0, [⟨12,303⟩]⟩,
    ⟨0, [⟨10,301⟩]⟩, ⟨0, [⟨9,299⟩]⟩,
    ⟨0, [⟨9,296⟩]⟩, ⟨0, [⟨8,294⟩]⟩,
    ⟨0, [⟨8,292⟩]⟩, ⟨0, [⟨8,289⟩]⟩,
    ⟨30, [⟨8,286⟩]⟩,
    ⟨49, [⟨8,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_160 : Segment quarter 20 160 192 10224 :=
  Segment.checked 160 192 10224 [
    ⟨61, [⟨8,280⟩]⟩, ⟨72, [⟨8,277⟩]⟩,
    ⟨80, [⟨7,274⟩]⟩, ⟨88, [⟨5,270⟩]⟩,
    ⟨94, [⟨0,267⟩]⟩, ⟨100, [⟨0,263⟩]⟩,
    ⟨105, [⟨0,260⟩]⟩, ⟨110, [⟨0,256⟩]⟩,
    ⟨114, [⟨0,252⟩]⟩, ⟨118, [⟨0,248⟩]⟩,
    ⟨121, [⟨0,243⟩]⟩, ⟨124, [⟨0,239⟩]⟩,
    ⟨126, [⟨0,234⟩]⟩, ⟨128, [⟨0,230⟩]⟩,
    ⟨130, [⟨0,225⟩]⟩, ⟨131, [⟨0,220⟩]⟩,
    ⟨132, [⟨0,214⟩]⟩, ⟨132, [⟨0,209⟩]⟩,
    ⟨132, [⟨0,203⟩]⟩, ⟨131, [⟨0,198⟩]⟩,
    ⟨130, [⟨0,192⟩]⟩, ⟨129, [⟨0,185⟩]⟩,
    ⟨127, [⟨0,179⟩]⟩, ⟨124, [⟨0,172⟩]⟩,
    ⟨121, [⟨0,165⟩]⟩, ⟨118, [⟨0,157⟩]⟩,
    ⟨114, [⟨0,150⟩]⟩, ⟨110, [⟨0,141⟩]⟩,
    ⟨104, [⟨0,132⟩]⟩, ⟨98, [⟨0,123⟩]⟩,
    ⟨92, [⟨0,113⟩]⟩,
    ⟨84, [⟨0,101⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_192 : Segment quarter 20 192 224 450 :=
  Segment.checked 192 224 450 [
    ⟨74, [⟨0,88⟩]⟩, ⟨63, [⟨0,73⟩]⟩,
    ⟨48, [⟨0,55⟩]⟩, ⟨25, [⟨0,24⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment020_224 : Segment quarter 20 224 256 0 :=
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
theorem segment020_256 : Segment quarter 20 256 288 0 :=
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
theorem segment020_288 : Segment quarter 20 288 320 4188 :=
  Segment.checked 288 320 4188 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,29⟩]⟩, ⟨47, [⟨0,52⟩]⟩,
    ⟨58, [⟨0,68⟩]⟩, ⟨66, [⟨0,80⟩]⟩,
    ⟨73, [⟨0,91⟩]⟩, ⟨79, [⟨0,101⟩]⟩,
    ⟨84, [⟨0,110⟩]⟩, ⟨88, [⟨0,118⟩]⟩,
    ⟨91, [⟨0,125⟩]⟩, ⟨93, [⟨0,132⟩]⟩,
    ⟨95, [⟨0,139⟩]⟩, ⟨97, [⟨0,145⟩]⟩,
    ⟨97, [⟨0,151⟩]⟩, ⟨97, [⟨0,157⟩]⟩,
    ⟨96, [⟨0,163⟩]⟩, ⟨95, [⟨0,168⟩]⟩,
    ⟨93, [⟨0,173⟩]⟩, ⟨90, [⟨0,177⟩]⟩,
    ⟨87, [⟨0,182⟩]⟩,
    ⟨84, [⟨0,186⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_320 : Segment quarter 20 320 352 6792 :=
  Segment.checked 320 352 6792 [
    ⟨79, [⟨6,191⟩]⟩, ⟨74, [⟨8,195⟩]⟩,
    ⟨68, [⟨9,198⟩]⟩, ⟨60, [⟨10,202⟩]⟩,
    ⟨51, [⟨10,206⟩]⟩, ⟨39, [⟨10,209⟩]⟩,
    ⟨19, [⟨10,212⟩]⟩, ⟨0, [⟨10,215⟩]⟩,
    ⟨0, [⟨10,218⟩]⟩, ⟨0, [⟨10,221⟩]⟩,
    ⟨0, [⟨10,223⟩]⟩, ⟨0, [⟨11,226⟩]⟩,
    ⟨0, [⟨12,228⟩]⟩, ⟨0, [⟨14,230⟩]⟩,
    ⟨0, [⟨16,232⟩]⟩, ⟨0, [⟨18,234⟩]⟩,
    ⟨0, [⟨20,236⟩]⟩, ⟨0, [⟨23,237⟩]⟩,
    ⟨0, [⟨25,239⟩]⟩, ⟨0, [⟨28,240⟩]⟩,
    ⟨0, [⟨31,241⟩]⟩, ⟨0, [⟨35,242⟩]⟩,
    ⟨0, [⟨38,243⟩]⟩, ⟨0, [⟨42,243⟩]⟩,
    ⟨0, [⟨46,244⟩]⟩, ⟨0, [⟨50,244⟩]⟩,
    ⟨0, [⟨54,244⟩]⟩, ⟨0, [⟨58,244⟩]⟩,
    ⟨0, [⟨63,244⟩]⟩, ⟨0, [⟨68,243⟩]⟩,
    ⟨0, [⟨72,242⟩]⟩,
    ⟨0, [⟨78,241⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_352 : Segment quarter 20 352 384 1128 :=
  Segment.checked 352 384 1128 [
    ⟨0, [⟨83,240⟩]⟩, ⟨0, [⟨89,238⟩]⟩,
    ⟨0, [⟨94,236⟩]⟩, ⟨0, [⟨101,234⟩]⟩,
    ⟨0, [⟨107,231⟩]⟩, ⟨0, [⟨115,228⟩]⟩,
    ⟨0, [⟨122,224⟩]⟩, ⟨0, [⟨131,219⟩]⟩,
    ⟨0, [⟨141,212⟩]⟩, ⟨0, [⟨154,203⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment020_384 : Segment quarter 20 384 416 3790 :=
  Segment.checked 384 416 3790 [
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
    ⟨107, [⟨0,122⟩]⟩, ⟨119, [⟨0,136⟩]⟩,
    ⟨130, [⟨0,148⟩]⟩, ⟨139, [⟨0,159⟩]⟩,
    ⟨148, [⟨0,170⟩]⟩, ⟨157, [⟨0,180⟩]⟩,
    ⟨165, [⟨0,189⟩]⟩, ⟨172, [⟨0,198⟩]⟩,
    ⟨180, [⟨0,207⟩]⟩,
    ⟨186, [⟨0,215⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_416 : Segment quarter 20 416 448 18020 :=
  Segment.checked 416 448 18020 [
    ⟨193, [⟨0,223⟩]⟩, ⟨199, [⟨0,230⟩]⟩,
    ⟨204, [⟨0,238⟩]⟩, ⟨210, [⟨0,245⟩]⟩,
    ⟨215, [⟨0,252⟩]⟩, ⟨220, [⟨0,259⟩]⟩,
    ⟨224, [⟨0,266⟩]⟩, ⟨229, [⟨0,272⟩]⟩,
    ⟨233, [⟨0,278⟩]⟩, ⟨236, [⟨0,285⟩]⟩,
    ⟨240, [⟨0,291⟩]⟩, ⟨243, [⟨0,297⟩]⟩,
    ⟨246, [⟨0,302⟩]⟩, ⟨249, [⟨0,308⟩]⟩,
    ⟨252, [⟨0,314⟩]⟩, ⟨254, [⟨0,319⟩]⟩,
    ⟨256, [⟨0,325⟩]⟩, ⟨258, [⟨0,330⟩]⟩,
    ⟨260, [⟨0,335⟩]⟩, ⟨262, [⟨0,340⟩]⟩,
    ⟨263, [⟨0,345⟩]⟩, ⟨264, [⟨0,350⟩]⟩,
    ⟨265, [⟨0,355⟩]⟩, ⟨266, [⟨0,360⟩]⟩,
    ⟨266, [⟨0,365⟩]⟩, ⟨266, [⟨0,369⟩]⟩,
    ⟨266, [⟨0,374⟩]⟩, ⟨266, [⟨0,378⟩]⟩,
    ⟨265, [⟨0,383⟩]⟩, ⟨264, [⟨0,387⟩]⟩,
    ⟨263, [⟨0,391⟩]⟩,
    ⟨262, [⟨0,395⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_448 : Segment quarter 20 448 480 21130 :=
  Segment.checked 448 480 21130 [
    ⟨261, [⟨0,399⟩]⟩, ⟨259, [⟨0,403⟩]⟩,
    ⟨257, [⟨0,402⟩, ⟨402,407⟩]⟩, ⟨255, [⟨0,384⟩, ⟨384,411⟩]⟩,
    ⟨253, [⟨0,384⟩, ⟨384,415⟩]⟩, ⟨251, [⟨0,384⟩, ⟨384,419⟩]⟩,
    ⟨248, [⟨0,384⟩, ⟨384,422⟩]⟩, ⟨246, [⟨0,384⟩, ⟨384,426⟩]⟩,
    ⟨243, [⟨0,384⟩, ⟨384,429⟩]⟩, ⟨240, [⟨0,384⟩, ⟨384,433⟩]⟩,
    ⟨237, [⟨0,384⟩, ⟨384,436⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨201, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨196, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨192, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨187, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨182, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨176, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨171, [⟨0,192⟩, ⟨192,478⟩]⟩,
    ⟨166, [⟨0,192⟩, ⟨192,480⟩]⟩, ⟨160, [⟨0,192⟩, ⟨192,482⟩]⟩,
    ⟨154, [⟨0,384⟩, ⟨384,484⟩]⟩, ⟨148, [⟨0,384⟩, ⟨384,486⟩]⟩,
    ⟨143, [⟨0,384⟩, ⟨384,488⟩]⟩,
    ⟨137, [⟨0,490⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment020_480 : Segment quarter 20 480 512 16842 :=
  Segment.checked 480 512 16842 [
    ⟨130, [⟨0,492⟩]⟩, ⟨124, [⟨0,493⟩]⟩,
    ⟨118, [⟨0,495⟩]⟩, ⟨112, [⟨0,496⟩]⟩,
    ⟨105, [⟨0,498⟩]⟩, ⟨99, [⟨0,499⟩]⟩,
    ⟨92, [⟨0,500⟩]⟩, ⟨85, [⟨0,501⟩]⟩,
    ⟨78, [⟨0,503⟩]⟩, ⟨71, [⟨9,504⟩]⟩,
    ⟨64, [⟨21,505⟩]⟩, ⟨57, [⟨26,505⟩]⟩,
    ⟨50, [⟨29,506⟩]⟩, ⟨42, [⟨30,507⟩]⟩,
    ⟨34, [⟨32,508⟩]⟩, ⟨26, [⟨33,508⟩]⟩,
    ⟨16, [⟨33,509⟩]⟩, ⟨0, [⟨34,509⟩]⟩,
    ⟨0, [⟨36,510⟩]⟩, ⟨0, [⟨37,510⟩]⟩,
    ⟨0, [⟨39,510⟩]⟩, ⟨0, [⟨41,510⟩]⟩,
    ⟨0, [⟨44,510⟩]⟩, ⟨0, [⟨46,510⟩]⟩,
    ⟨0, [⟨49,510⟩]⟩, ⟨16, [⟨52,509⟩]⟩,
    ⟨26, [⟨55,509⟩]⟩, ⟨34, [⟨58,508⟩]⟩,
    ⟨42, [⟨60,508⟩]⟩, ⟨49, [⟨62,507⟩]⟩,
    ⟨57, [⟨0,14⟩, ⟨63,507⟩]⟩,
    ⟨64, [⟨0,27⟩, ⟨63,506⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row020 : Segment quarter 20 0 512 147174 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment020_000 segment020_032) (Segment.join segment020_064 segment020_096)) (Segment.join (Segment.join segment020_128 segment020_160) (Segment.join segment020_192 segment020_224))) (Segment.join (Segment.join (Segment.join segment020_256 segment020_288) (Segment.join segment020_320 segment020_352)) (Segment.join (Segment.join segment020_384 segment020_416) (Segment.join segment020_448 segment020_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_000 : Segment quarter 21 0 32 20670 :=
  Segment.checked 0 32 20670 [
    ⟨75, [⟨0,43⟩, ⟨63,504⟩]⟩, ⟨82, [⟨0,48⟩, ⟨48,60⟩, ⟨60,96⟩, ⟨96,503⟩]⟩,
    ⟨88, [⟨0,48⟩, ⟨48,72⟩, ⟨72,502⟩]⟩, ⟨95, [⟨0,72⟩, ⟨72,501⟩]⟩,
    ⟨102, [⟨0,96⟩, ⟨96,500⟩]⟩, ⟨109, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨115, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨122, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨128, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨141, [⟨0,96⟩, ⟨96,491⟩]⟩, ⟨147, [⟨0,96⟩, ⟨96,490⟩]⟩,
    ⟨153, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩, ⟨159, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩,
    ⟨165, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩, ⟨170, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩,
    ⟨176, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩, ⟨182, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩,
    ⟨187, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨192, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨197, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨202, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨207, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨212, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,441⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_032 : Segment quarter 21 32 64 20742 :=
  Segment.checked 32 64 20742 [
    ⟨248, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,379⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,357⟩]⟩,
    ⟨278, [⟨0,336⟩, ⟨336,352⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,347⟩]⟩,
    ⟨276, [⟨0,336⟩, ⟨336,343⟩]⟩, ⟨274, [⟨0,337⟩, ⟨337,338⟩]⟩,
    ⟨272, [⟨0,333⟩]⟩, ⟨271, [⟨0,328⟩]⟩,
    ⟨268, [⟨0,323⟩]⟩, ⟨266, [⟨0,318⟩]⟩,
    ⟨264, [⟨0,313⟩]⟩,
    ⟨261, [⟨0,308⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_064 : Segment quarter 21 64 96 11107 :=
  Segment.checked 64 96 11107 [
    ⟨258, [⟨0,302⟩]⟩, ⟨255, [⟨0,297⟩]⟩,
    ⟨251, [⟨0,292⟩]⟩, ⟨248, [⟨0,286⟩]⟩,
    ⟨244, [⟨0,280⟩]⟩, ⟨240, [⟨0,274⟩]⟩,
    ⟨236, [⟨0,268⟩]⟩, ⟨231, [⟨0,262⟩]⟩,
    ⟨227, [⟨0,256⟩]⟩, ⟨222, [⟨0,250⟩]⟩,
    ⟨216, [⟨0,243⟩]⟩, ⟨211, [⟨0,237⟩]⟩,
    ⟨205, [⟨0,230⟩]⟩, ⟨199, [⟨0,223⟩]⟩,
    ⟨193, [⟨0,215⟩]⟩, ⟨186, [⟨0,208⟩]⟩,
    ⟨179, [⟨0,200⟩]⟩, ⟨172, [⟨0,192⟩]⟩,
    ⟨164, [⟨0,184⟩]⟩, ⟨156, [⟨0,175⟩]⟩,
    ⟨148, [⟨0,165⟩]⟩, ⟨139, [⟨0,155⟩]⟩,
    ⟨129, [⟨0,145⟩]⟩, ⟨118, [⟨0,133⟩]⟩,
    ⟨107, [⟨0,121⟩]⟩, ⟨94, [⟨0,106⟩]⟩,
    ⟨80, [⟨0,90⟩]⟩, ⟨62, [⟨0,70⟩]⟩,
    ⟨37, [⟨0,41⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_096 : Segment quarter 21 96 128 3230 :=
  Segment.checked 96 128 3230 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨209,257⟩]⟩, ⟨0, [⟨196,268⟩]⟩,
    ⟨0, [⟨186,275⟩]⟩, ⟨0, [⟨177,281⟩]⟩,
    ⟨0, [⟨169,286⟩]⟩, ⟨0, [⟨162,290⟩]⟩,
    ⟨0, [⟨155,294⟩]⟩, ⟨0, [⟨149,297⟩]⟩,
    ⟨0, [⟨143,301⟩]⟩, ⟨0, [⟨137,303⟩]⟩,
    ⟨0, [⟨131,306⟩]⟩, ⟨0, [⟨125,308⟩]⟩,
    ⟨0, [⟨120,310⟩]⟩, ⟨0, [⟨115,312⟩]⟩,
    ⟨0, [⟨110,314⟩]⟩, ⟨0, [⟨105,315⟩]⟩,
    ⟨0, [⟨100,317⟩]⟩, ⟨0, [⟨95,318⟩]⟩,
    ⟨0, [⟨91,319⟩]⟩,
    ⟨0, [⟨86,320⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_128 : Segment quarter 21 128 160 9018 :=
  Segment.checked 128 160 9018 [
    ⟨0, [⟨82,321⟩]⟩, ⟨0, [⟨77,321⟩]⟩,
    ⟨0, [⟨73,322⟩]⟩, ⟨0, [⟨69,322⟩]⟩,
    ⟨0, [⟨65,322⟩]⟩, ⟨0, [⟨61,323⟩]⟩,
    ⟨0, [⟨57,322⟩]⟩, ⟨0, [⟨54,322⟩]⟩,
    ⟨0, [⟨50,322⟩]⟩, ⟨0, [⟨46,321⟩]⟩,
    ⟨0, [⟨43,321⟩]⟩, ⟨0, [⟨40,320⟩]⟩,
    ⟨0, [⟨37,319⟩]⟩, ⟨0, [⟨33,318⟩]⟩,
    ⟨0, [⟨31,317⟩]⟩, ⟨0, [⟨28,316⟩]⟩,
    ⟨0, [⟨25,315⟩]⟩, ⟨0, [⟨22,314⟩]⟩,
    ⟨0, [⟨20,312⟩]⟩, ⟨0, [⟨18,311⟩]⟩,
    ⟨0, [⟨16,309⟩]⟩, ⟨0, [⟨14,307⟩]⟩,
    ⟨0, [⟨12,305⟩]⟩, ⟨0, [⟨11,303⟩]⟩,
    ⟨0, [⟨10,301⟩]⟩, ⟨0, [⟨9,299⟩]⟩,
    ⟨0, [⟨8,297⟩]⟩, ⟨0, [⟨8,294⟩]⟩,
    ⟨0, [⟨8,292⟩]⟩, ⟨21, [⟨8,289⟩]⟩,
    ⟨44, [⟨8,286⟩]⟩,
    ⟨58, [⟨8,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_160 : Segment quarter 21 160 192 10219 :=
  Segment.checked 160 192 10219 [
    ⟨69, [⟨8,280⟩]⟩, ⟨78, [⟨7,277⟩]⟩,
    ⟨86, [⟨6,273⟩]⟩, ⟨92, [⟨1,270⟩]⟩,
    ⟨99, [⟨0,266⟩]⟩, ⟨104, [⟨0,263⟩]⟩,
    ⟨109, [⟨0,259⟩]⟩, ⟨113, [⟨0,255⟩]⟩,
    ⟨117, [⟨0,251⟩]⟩, ⟨120, [⟨0,247⟩]⟩,
    ⟨123, [⟨0,242⟩]⟩, ⟨126, [⟨0,238⟩]⟩,
    ⟨128, [⟨0,233⟩]⟩, ⟨130, [⟨0,228⟩]⟩,
    ⟨131, [⟨0,223⟩]⟩, ⟨132, [⟨0,218⟩]⟩,
    ⟨133, [⟨0,213⟩]⟩, ⟨133, [⟨0,207⟩]⟩,
    ⟨133, [⟨0,202⟩]⟩, ⟨132, [⟨0,196⟩]⟩,
    ⟨131, [⟨0,190⟩]⟩, ⟨129, [⟨0,183⟩]⟩,
    ⟨127, [⟨0,177⟩]⟩, ⟨124, [⟨0,170⟩]⟩,
    ⟨121, [⟨0,162⟩]⟩, ⟨117, [⟨0,155⟩]⟩,
    ⟨113, [⟨0,147⟩]⟩, ⟨108, [⟨0,138⟩]⟩,
    ⟨102, [⟨0,129⟩]⟩, ⟨96, [⟨0,119⟩]⟩,
    ⟨89, [⟨0,108⟩]⟩,
    ⟨80, [⟨0,97⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_192 : Segment quarter 21 192 224 364 :=
  Segment.checked 192 224 364 [
    ⟨70, [⟨0,83⟩]⟩, ⟨58, [⟨0,67⟩]⟩,
    ⟨41, [⟨0,45⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment021_224 : Segment quarter 21 224 256 0 :=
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
theorem segment021_256 : Segment quarter 21 256 288 0 :=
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
theorem segment021_288 : Segment quarter 21 288 320 4264 :=
  Segment.checked 288 320 4264 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨15, []⟩,
    ⟨38, [⟨0,39⟩]⟩, ⟨52, [⟨0,59⟩]⟩,
    ⟨61, [⟨0,73⟩]⟩, ⟨69, [⟨0,85⟩]⟩,
    ⟨75, [⟨0,95⟩]⟩, ⟨81, [⟨0,104⟩]⟩,
    ⟨85, [⟨0,113⟩]⟩, ⟨88, [⟨0,120⟩]⟩,
    ⟨91, [⟨0,128⟩]⟩, ⟨94, [⟨0,135⟩]⟩,
    ⟨95, [⟨0,141⟩]⟩, ⟨96, [⟨0,147⟩]⟩,
    ⟨96, [⟨0,153⟩]⟩, ⟨96, [⟨0,159⟩]⟩,
    ⟨95, [⟨0,164⟩]⟩, ⟨93, [⟨0,169⟩]⟩,
    ⟨91, [⟨0,174⟩]⟩, ⟨88, [⟨0,178⟩]⟩,
    ⟨84, [⟨0,183⟩]⟩,
    ⟨80, [⟨5,187⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_320 : Segment quarter 21 320 352 6647 :=
  Segment.checked 320 352 6647 [
    ⟨76, [⟨8,191⟩]⟩, ⟨70, [⟨9,195⟩]⟩,
    ⟨63, [⟨10,199⟩]⟩, ⟨54, [⟨10,202⟩]⟩,
    ⟨43, [⟨10,206⟩]⟩, ⟨27, [⟨10,209⟩]⟩,
    ⟨0, [⟨10,212⟩]⟩, ⟨0, [⟨10,215⟩]⟩,
    ⟨0, [⟨10,218⟩]⟩, ⟨0, [⟨10,221⟩]⟩,
    ⟨0, [⟨11,223⟩]⟩, ⟨0, [⟨12,225⟩]⟩,
    ⟨0, [⟨13,228⟩]⟩, ⟨0, [⟨15,230⟩]⟩,
    ⟨0, [⟨17,231⟩]⟩, ⟨0, [⟨19,233⟩]⟩,
    ⟨0, [⟨22,235⟩]⟩, ⟨0, [⟨25,236⟩]⟩,
    ⟨0, [⟨27,238⟩]⟩, ⟨0, [⟨31,239⟩]⟩,
    ⟨0, [⟨34,240⟩]⟩, ⟨0, [⟨37,241⟩]⟩,
    ⟨0, [⟨41,241⟩]⟩, ⟨0, [⟨45,242⟩]⟩,
    ⟨0, [⟨49,242⟩]⟩, ⟨0, [⟨53,242⟩]⟩,
    ⟨0, [⟨57,242⟩]⟩, ⟨0, [⟨62,242⟩]⟩,
    ⟨0, [⟨66,241⟩]⟩, ⟨0, [⟨71,240⟩]⟩,
    ⟨0, [⟨76,239⟩]⟩,
    ⟨0, [⟨82,238⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_352 : Segment quarter 21 352 384 967 :=
  Segment.checked 352 384 967 [
    ⟨0, [⟨87,236⟩]⟩, ⟨0, [⟨93,234⟩]⟩,
    ⟨0, [⟨99,232⟩]⟩, ⟨0, [⟨106,229⟩]⟩,
    ⟨0, [⟨113,226⟩]⟩, ⟨0, [⟨121,222⟩]⟩,
    ⟨0, [⟨130,217⟩]⟩, ⟨0, [⟨140,211⟩]⟩,
    ⟨0, [⟨153,202⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment021_384 : Segment quarter 21 384 416 3943 :=
  Segment.checked 384 416 3943 [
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
    ⟨85, [⟨0,97⟩]⟩, ⟨100, [⟨0,114⟩]⟩,
    ⟨112, [⟨0,128⟩]⟩, ⟨123, [⟨0,141⟩]⟩,
    ⟨134, [⟨0,153⟩]⟩, ⟨143, [⟨0,164⟩]⟩,
    ⟨152, [⟨0,174⟩]⟩, ⟨160, [⟨0,184⟩]⟩,
    ⟨168, [⟨0,193⟩]⟩, ⟨175, [⟨0,202⟩]⟩,
    ⟨182, [⟨0,210⟩]⟩,
    ⟨189, [⟨0,218⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_416 : Segment quarter 21 416 448 18117 :=
  Segment.checked 416 448 18117 [
    ⟨195, [⟨0,226⟩]⟩, ⟨201, [⟨0,234⟩]⟩,
    ⟨206, [⟨0,241⟩]⟩, ⟨212, [⟨0,248⟩]⟩,
    ⟨217, [⟨0,255⟩]⟩, ⟨221, [⟨0,262⟩]⟩,
    ⟨226, [⟨0,268⟩]⟩, ⟨230, [⟨0,275⟩]⟩,
    ⟨234, [⟨0,281⟩]⟩, ⟨238, [⟨0,287⟩]⟩,
    ⟨241, [⟨0,293⟩]⟩, ⟨244, [⟨0,299⟩]⟩,
    ⟨247, [⟨0,305⟩]⟩, ⟨250, [⟨0,311⟩]⟩,
    ⟨253, [⟨0,316⟩]⟩, ⟨255, [⟨0,322⟩]⟩,
    ⟨257, [⟨0,327⟩]⟩, ⟨259, [⟨0,332⟩]⟩,
    ⟨261, [⟨0,337⟩]⟩, ⟨262, [⟨0,343⟩]⟩,
    ⟨263, [⟨0,348⟩]⟩, ⟨264, [⟨0,352⟩]⟩,
    ⟨265, [⟨0,357⟩]⟩, ⟨265, [⟨0,362⟩]⟩,
    ⟨266, [⟨0,367⟩]⟩, ⟨266, [⟨0,371⟩]⟩,
    ⟨265, [⟨0,376⟩]⟩, ⟨265, [⟨0,380⟩]⟩,
    ⟨264, [⟨0,385⟩]⟩, ⟨263, [⟨0,389⟩]⟩,
    ⟨262, [⟨0,393⟩]⟩,
    ⟨261, [⟨0,397⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_448 : Segment quarter 21 448 480 21097 :=
  Segment.checked 448 480 21097 [
    ⟨259, [⟨0,401⟩]⟩, ⟨258, [⟨0,405⟩]⟩,
    ⟨256, [⟨0,384⟩, ⟨384,409⟩]⟩, ⟨254, [⟨0,384⟩, ⟨384,413⟩]⟩,
    ⟨252, [⟨0,384⟩, ⟨384,417⟩]⟩, ⟨249, [⟨0,384⟩, ⟨384,420⟩]⟩,
    ⟨247, [⟨0,384⟩, ⟨384,424⟩]⟩, ⟨244, [⟨0,384⟩, ⟨384,428⟩]⟩,
    ⟨241, [⟨0,384⟩, ⟨384,431⟩]⟩, ⟨238, [⟨0,384⟩, ⟨384,434⟩]⟩,
    ⟨235, [⟨0,384⟩, ⟨384,438⟩]⟩, ⟨231, [⟨0,384⟩, ⟨384,441⟩]⟩,
    ⟨228, [⟨0,384⟩, ⟨384,444⟩]⟩, ⟨224, [⟨0,384⟩, ⟨384,447⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨194, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨189, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨184, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨179, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨173, [⟨0,384⟩, ⟨384,477⟩]⟩, ⟨168, [⟨0,384⟩, ⟨384,479⟩]⟩,
    ⟨162, [⟨0,384⟩, ⟨384,481⟩]⟩, ⟨157, [⟨0,384⟩, ⟨384,483⟩]⟩,
    ⟨151, [⟨0,384⟩, ⟨384,485⟩]⟩, ⟨145, [⟨0,487⟩]⟩,
    ⟨139, [⟨0,489⟩]⟩,
    ⟨133, [⟨0,491⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment021_480 : Segment quarter 21 480 512 16789 :=
  Segment.checked 480 512 16789 [
    ⟨127, [⟨0,492⟩]⟩, ⟨121, [⟨0,494⟩]⟩,
    ⟨114, [⟨0,495⟩]⟩, ⟨108, [⟨0,497⟩]⟩,
    ⟨101, [⟨0,498⟩]⟩, ⟨95, [⟨0,500⟩]⟩,
    ⟨88, [⟨0,501⟩]⟩, ⟨81, [⟨0,502⟩]⟩,
    ⟨74, [⟨0,503⟩]⟩, ⟨67, [⟨18,504⟩]⟩,
    ⟨60, [⟨24,505⟩]⟩, ⟨53, [⟨27,506⟩]⟩,
    ⟨45, [⟨29,507⟩]⟩, ⟨38, [⟨30,507⟩]⟩,
    ⟨29, [⟨32,508⟩]⟩, ⟨20, [⟨32,508⟩]⟩,
    ⟨8, [⟨33,509⟩]⟩, ⟨0, [⟨34,509⟩]⟩,
    ⟨0, [⟨36,510⟩]⟩, ⟨0, [⟨38,510⟩]⟩,
    ⟨0, [⟨40,510⟩]⟩, ⟨0, [⟨42,510⟩]⟩,
    ⟨0, [⟨45,510⟩]⟩, ⟨0, [⟨48,510⟩]⟩,
    ⟨9, [⟨51,509⟩]⟩, ⟨21, [⟨54,509⟩]⟩,
    ⟨30, [⟨57,508⟩]⟩, ⟨38, [⟨59,508⟩]⟩,
    ⟨46, [⟨62,507⟩]⟩, ⟨53, [⟨63,507⟩]⟩,
    ⟨60, [⟨0,21⟩, ⟨64,506⟩]⟩,
    ⟨68, [⟨0,32⟩, ⟨64,505⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row021 : Segment quarter 21 0 512 147174 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment021_000 segment021_032) (Segment.join segment021_064 segment021_096)) (Segment.join (Segment.join segment021_128 segment021_160) (Segment.join segment021_192 segment021_224))) (Segment.join (Segment.join (Segment.join segment021_256 segment021_288) (Segment.join segment021_320 segment021_352)) (Segment.join (Segment.join segment021_384 segment021_416) (Segment.join segment021_448 segment021_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_000 : Segment quarter 22 0 32 20732 :=
  Segment.checked 0 32 20732 [
    ⟨78, [⟨0,50⟩, ⟨63,504⟩]⟩, ⟨85, [⟨0,48⟩, ⟨48,72⟩, ⟨72,503⟩]⟩,
    ⟨92, [⟨0,72⟩, ⟨72,502⟩]⟩, ⟨99, [⟨0,48⟩, ⟨48,96⟩, ⟨96,501⟩]⟩,
    ⟨105, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨112, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨125, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨131, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨138, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨144, [⟨0,96⟩, ⟨96,490⟩]⟩, ⟨150, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩,
    ⟨156, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩, ⟨162, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩,
    ⟨168, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩, ⟨173, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩,
    ⟨179, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩, ⟨184, [⟨0,192⟩, ⟨192,477⟩]⟩,
    ⟨190, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,439⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_032 : Segment quarter 22 32 64 20694 :=
  Segment.checked 32 64 20694 [
    ⟨250, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨277, [⟨0,336⟩, ⟨336,345⟩]⟩,
    ⟨275, [⟨0,336⟩, ⟨336,340⟩]⟩, ⟨274, [⟨0,336⟩]⟩,
    ⟨272, [⟨0,331⟩]⟩, ⟨270, [⟨0,326⟩]⟩,
    ⟨268, [⟨0,321⟩]⟩, ⟨265, [⟨0,316⟩]⟩,
    ⟨263, [⟨0,311⟩]⟩,
    ⟨260, [⟨0,305⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_064 : Segment quarter 22 64 96 10880 :=
  Segment.checked 64 96 10880 [
    ⟨257, [⟨0,300⟩]⟩, ⟨254, [⟨0,294⟩]⟩,
    ⟨250, [⟨0,289⟩]⟩, ⟨246, [⟨0,283⟩]⟩,
    ⟨242, [⟨0,277⟩]⟩, ⟨238, [⟨0,272⟩]⟩,
    ⟨234, [⟨0,266⟩]⟩, ⟨229, [⟨0,260⟩]⟩,
    ⟨225, [⟨0,253⟩]⟩, ⟨219, [⟨0,247⟩]⟩,
    ⟨214, [⟨0,240⟩]⟩, ⟨209, [⟨0,234⟩]⟩,
    ⟨203, [⟨0,227⟩]⟩, ⟨197, [⟨0,220⟩]⟩,
    ⟨190, [⟨0,212⟩]⟩, ⟨183, [⟨0,205⟩]⟩,
    ⟨176, [⟨0,197⟩]⟩, ⟨169, [⟨0,188⟩]⟩,
    ⟨161, [⟨0,180⟩]⟩, ⟨153, [⟨0,171⟩]⟩,
    ⟨144, [⟨0,161⟩]⟩, ⟨135, [⟨0,151⟩]⟩,
    ⟨125, [⟨0,140⟩]⟩, ⟨114, [⟨0,128⟩]⟩,
    ⟨102, [⟨0,115⟩]⟩, ⟨89, [⟨0,100⟩]⟩,
    ⟨73, [⟨0,83⟩]⟩, ⟨54, [⟨0,60⟩]⟩,
    ⟨21, [⟨0,21⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_096 : Segment quarter 22 96 128 3472 :=
  Segment.checked 96 128 3472 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨210,259⟩]⟩,
    ⟨0, [⟨197,269⟩]⟩, ⟨0, [⟨187,276⟩]⟩,
    ⟨0, [⟨178,282⟩]⟩, ⟨0, [⟨171,287⟩]⟩,
    ⟨0, [⟨163,291⟩]⟩, ⟨0, [⟨156,295⟩]⟩,
    ⟨0, [⟨150,299⟩]⟩, ⟨0, [⟨144,302⟩]⟩,
    ⟨0, [⟨138,305⟩]⟩, ⟨0, [⟨132,307⟩]⟩,
    ⟨0, [⟨127,309⟩]⟩, ⟨0, [⟨121,312⟩]⟩,
    ⟨0, [⟨116,313⟩]⟩, ⟨0, [⟨111,315⟩]⟩,
    ⟨0, [⟨106,317⟩]⟩, ⟨0, [⟨101,318⟩]⟩,
    ⟨0, [⟨96,319⟩]⟩, ⟨0, [⟨92,320⟩]⟩,
    ⟨0, [⟨87,321⟩]⟩,
    ⟨0, [⟨83,322⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_128 : Segment quarter 22 128 160 9133 :=
  Segment.checked 128 160 9133 [
    ⟨0, [⟨79,323⟩]⟩, ⟨0, [⟨74,323⟩]⟩,
    ⟨0, [⟨70,324⟩]⟩, ⟨0, [⟨66,324⟩]⟩,
    ⟨0, [⟨62,324⟩]⟩, ⟨0, [⟨58,324⟩]⟩,
    ⟨0, [⟨55,324⟩]⟩, ⟨0, [⟨51,324⟩]⟩,
    ⟨0, [⟨48,323⟩]⟩, ⟨0, [⟨44,323⟩]⟩,
    ⟨0, [⟨41,322⟩]⟩, ⟨0, [⟨38,321⟩]⟩,
    ⟨0, [⟨34,320⟩]⟩, ⟨0, [⟨31,319⟩]⟩,
    ⟨0, [⟨29,318⟩]⟩, ⟨0, [⟨26,317⟩]⟩,
    ⟨0, [⟨23,316⟩]⟩, ⟨0, [⟨21,314⟩]⟩,
    ⟨0, [⟨18,313⟩]⟩, ⟨0, [⟨16,311⟩]⟩,
    ⟨0, [⟨14,309⟩]⟩, ⟨0, [⟨13,308⟩]⟩,
    ⟨0, [⟨11,306⟩]⟩, ⟨0, [⟨10,304⟩]⟩,
    ⟨0, [⟨9,301⟩]⟩, ⟨0, [⟨9,299⟩]⟩,
    ⟨0, [⟨8,297⟩]⟩, ⟨0, [⟨8,294⟩]⟩,
    ⟨0, [⟨8,291⟩]⟩, ⟨38, [⟨8,289⟩]⟩,
    ⟨54, [⟨8,286⟩]⟩,
    ⟨65, [⟨8,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_160 : Segment quarter 22 160 192 10202 :=
  Segment.checked 160 192 10202 [
    ⟨75, [⟨7,280⟩]⟩, ⟨83, [⟨6,276⟩]⟩,
    ⟨91, [⟨4,273⟩]⟩, ⟨97, [⟨0,269⟩]⟩,
    ⟨103, [⟨0,266⟩]⟩, ⟨108, [⟨0,262⟩]⟩,
    ⟨112, [⟨0,258⟩]⟩, ⟨116, [⟨0,254⟩]⟩,
    ⟨120, [⟨0,250⟩]⟩, ⟨123, [⟨0,246⟩]⟩,
    ⟨126, [⟨0,241⟩]⟩, ⟨128, [⟨0,237⟩]⟩,
    ⟨130, [⟨0,232⟩]⟩, ⟨131, [⟨0,227⟩]⟩,
    ⟨133, [⟨0,222⟩]⟩, ⟨133, [⟨0,217⟩]⟩,
    ⟨134, [⟨0,211⟩]⟩, ⟨134, [⟨0,206⟩]⟩,
    ⟨133, [⟨0,200⟩]⟩, ⟨132, [⟨0,194⟩]⟩,
    ⟨131, [⟨0,188⟩]⟩, ⟨129, [⟨0,181⟩]⟩,
    ⟨126, [⟨0,174⟩]⟩, ⟨123, [⟨0,167⟩]⟩,
    ⟨120, [⟨0,160⟩]⟩, ⟨116, [⟨0,152⟩]⟩,
    ⟨111, [⟨0,144⟩]⟩, ⟨106, [⟨0,135⟩]⟩,
    ⟨100, [⟨0,125⟩]⟩, ⟨94, [⟨0,115⟩]⟩,
    ⟨86, [⟨0,104⟩]⟩,
    ⟨77, [⟨0,92⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_192 : Segment quarter 22 192 224 319 :=
  Segment.checked 192 224 319 [
    ⟨66, [⟨0,77⟩]⟩, ⟨52, [⟨0,59⟩]⟩,
    ⟨32, [⟨0,33⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment022_224 : Segment quarter 22 224 256 0 :=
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
theorem segment022_256 : Segment quarter 22 256 288 0 :=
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
theorem segment022_288 : Segment quarter 22 288 320 4340 :=
  Segment.checked 288 320 4340 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨27, [⟨0,20⟩]⟩,
    ⟨44, [⟨0,48⟩]⟩, ⟨55, [⟨0,64⟩]⟩,
    ⟨64, [⟨0,77⟩]⟩, ⟨71, [⟨0,88⟩]⟩,
    ⟨77, [⟨0,98⟩]⟩, ⟨82, [⟨0,107⟩]⟩,
    ⟨86, [⟨0,115⟩]⟩, ⟨89, [⟨0,123⟩]⟩,
    ⟨92, [⟨0,130⟩]⟩, ⟨94, [⟨0,137⟩]⟩,
    ⟨95, [⟨0,143⟩]⟩, ⟨95, [⟨0,149⟩]⟩,
    ⟨95, [⟨0,155⟩]⟩, ⟨94, [⟨0,160⟩]⟩,
    ⟨93, [⟨0,165⟩]⟩, ⟨91, [⟨0,170⟩]⟩,
    ⟨88, [⟨0,175⟩]⟩, ⟨85, [⟨0,179⟩]⟩,
    ⟨81, [⟨3,184⟩]⟩,
    ⟨77, [⟨7,188⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_320 : Segment quarter 22 320 352 6492 :=
  Segment.checked 320 352 6492 [
    ⟨71, [⟨9,192⟩]⟩, ⟨65, [⟨10,196⟩]⟩,
    ⟨57, [⟨10,199⟩]⟩, ⟨47, [⟨10,203⟩]⟩,
    ⟨33, [⟨10,206⟩]⟩, ⟨0, [⟨10,209⟩]⟩,
    ⟨0, [⟨10,212⟩]⟩, ⟨0, [⟨10,215⟩]⟩,
    ⟨0, [⟨10,218⟩]⟩, ⟨0, [⟨11,220⟩]⟩,
    ⟨0, [⟨12,223⟩]⟩, ⟨0, [⟨13,225⟩]⟩,
    ⟨0, [⟨15,227⟩]⟩, ⟨0, [⟨16,229⟩]⟩,
    ⟨0, [⟨19,231⟩]⟩, ⟨0, [⟨21,232⟩]⟩,
    ⟨0, [⟨24,234⟩]⟩, ⟨0, [⟨27,235⟩]⟩,
    ⟨0, [⟨30,236⟩]⟩, ⟨0, [⟨33,237⟩]⟩,
    ⟨0, [⟨36,238⟩]⟩, ⟨0, [⟨40,239⟩]⟩,
    ⟨0, [⟨44,240⟩]⟩, ⟨0, [⟨48,240⟩]⟩,
    ⟨0, [⟨52,240⟩]⟩, ⟨0, [⟨56,240⟩]⟩,
    ⟨0, [⟨60,240⟩]⟩, ⟨0, [⟨65,239⟩]⟩,
    ⟨0, [⟨70,238⟩]⟩, ⟨0, [⟨75,237⟩]⟩,
    ⟨0, [⟨80,236⟩]⟩,
    ⟨0, [⟨86,235⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_352 : Segment quarter 22 352 384 817 :=
  Segment.checked 352 384 817 [
    ⟨0, [⟨92,233⟩]⟩, ⟨0, [⟨98,230⟩]⟩,
    ⟨0, [⟨105,228⟩]⟩, ⟨0, [⟨112,225⟩]⟩,
    ⟨0, [⟨120,221⟩]⟩, ⟨0, [⟨128,216⟩]⟩,
    ⟨0, [⟨139,209⟩]⟩, ⟨0, [⟨151,200⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment022_384 : Segment quarter 22 384 416 4122 :=
  Segment.checked 384 416 4122 [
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
    ⟨91, [⟨0,104⟩]⟩, ⟨105, [⟨0,120⟩]⟩,
    ⟨117, [⟨0,133⟩]⟩, ⟨128, [⟨0,146⟩]⟩,
    ⟨138, [⟨0,157⟩]⟩, ⟨147, [⟨0,168⟩]⟩,
    ⟨155, [⟨0,178⟩]⟩, ⟨163, [⟨0,187⟩]⟩,
    ⟨171, [⟨0,197⟩]⟩, ⟨178, [⟨0,205⟩]⟩,
    ⟨185, [⟨0,213⟩]⟩,
    ⟨191, [⟨0,221⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_416 : Segment quarter 22 416 448 18212 :=
  Segment.checked 416 448 18212 [
    ⟨197, [⟨0,229⟩]⟩, ⟨203, [⟨0,237⟩]⟩,
    ⟨209, [⟨0,244⟩]⟩, ⟨214, [⟨0,251⟩]⟩,
    ⟨219, [⟨0,258⟩]⟩, ⟨223, [⟨0,265⟩]⟩,
    ⟨227, [⟨0,271⟩]⟩, ⟨232, [⟨0,277⟩]⟩,
    ⟨235, [⟨0,284⟩]⟩, ⟨239, [⟨0,290⟩]⟩,
    ⟨242, [⟨0,296⟩]⟩, ⟨245, [⟨0,302⟩]⟩,
    ⟨248, [⟨0,307⟩]⟩, ⟨251, [⟨0,313⟩]⟩,
    ⟨253, [⟨0,319⟩]⟩, ⟨256, [⟨0,324⟩]⟩,
    ⟨258, [⟨0,329⟩]⟩, ⟨259, [⟨0,335⟩]⟩,
    ⟨261, [⟨0,340⟩]⟩, ⟨262, [⟨0,345⟩]⟩,
    ⟨263, [⟨0,350⟩]⟩, ⟨264, [⟨0,355⟩]⟩,
    ⟨265, [⟨0,359⟩]⟩, ⟨265, [⟨0,364⟩]⟩,
    ⟨265, [⟨0,369⟩]⟩, ⟨265, [⟨0,373⟩]⟩,
    ⟨265, [⟨0,378⟩]⟩, ⟨264, [⟨0,382⟩]⟩,
    ⟨263, [⟨0,386⟩]⟩, ⟨262, [⟨0,391⟩]⟩,
    ⟨261, [⟨0,395⟩]⟩,
    ⟨260, [⟨0,399⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_448 : Segment quarter 22 448 480 21064 :=
  Segment.checked 448 480 21064 [
    ⟨258, [⟨0,403⟩]⟩, ⟨256, [⟨0,407⟩]⟩,
    ⟨255, [⟨0,408⟩, ⟨408,411⟩]⟩, ⟨252, [⟨0,408⟩, ⟨408,415⟩]⟩,
    ⟨250, [⟨0,408⟩, ⟨408,418⟩]⟩, ⟨248, [⟨0,384⟩, ⟨384,422⟩]⟩,
    ⟨245, [⟨0,384⟩, ⟨384,426⟩]⟩, ⟨242, [⟨0,384⟩, ⟨384,429⟩]⟩,
    ⟨239, [⟨0,384⟩, ⟨384,433⟩]⟩, ⟨236, [⟨0,384⟩, ⟨384,436⟩]⟩,
    ⟨233, [⟨0,384⟩, ⟨384,439⟩]⟩, ⟨229, [⟨0,384⟩, ⟨384,442⟩]⟩,
    ⟨226, [⟨0,384⟩, ⟨384,446⟩]⟩, ⟨222, [⟨0,384⟩, ⟨384,449⟩]⟩,
    ⟨218, [⟨0,384⟩, ⟨384,452⟩]⟩, ⟨214, [⟨0,384⟩, ⟨384,455⟩]⟩,
    ⟨209, [⟨0,384⟩, ⟨384,457⟩]⟩, ⟨205, [⟨0,384⟩, ⟨384,460⟩]⟩,
    ⟨200, [⟨0,384⟩, ⟨384,463⟩]⟩, ⟨196, [⟨0,384⟩, ⟨384,465⟩]⟩,
    ⟨191, [⟨0,384⟩, ⟨384,468⟩]⟩, ⟨186, [⟨0,384⟩, ⟨384,471⟩]⟩,
    ⟨181, [⟨0,384⟩, ⟨384,473⟩]⟩, ⟨176, [⟨0,384⟩, ⟨384,475⟩]⟩,
    ⟨170, [⟨0,384⟩, ⟨384,478⟩]⟩, ⟨165, [⟨0,384⟩, ⟨384,480⟩]⟩,
    ⟨159, [⟨0,384⟩, ⟨384,482⟩]⟩, ⟨154, [⟨0,484⟩]⟩,
    ⟨148, [⟨0,486⟩]⟩, ⟨142, [⟨0,488⟩]⟩,
    ⟨136, [⟨0,489⟩]⟩,
    ⟨130, [⟨0,491⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment022_480 : Segment quarter 22 480 512 16738 :=
  Segment.checked 480 512 16738 [
    ⟨123, [⟨0,493⟩]⟩, ⟨117, [⟨0,494⟩]⟩,
    ⟨111, [⟨0,496⟩]⟩, ⟨104, [⟨0,497⟩]⟩,
    ⟨98, [⟨0,499⟩]⟩, ⟨91, [⟨0,500⟩]⟩,
    ⟨84, [⟨0,501⟩]⟩, ⟨77, [⟨0,502⟩]⟩,
    ⟨70, [⟨13,503⟩]⟩, ⟨63, [⟨22,504⟩]⟩,
    ⟨56, [⟨25,505⟩]⟩, ⟨49, [⟨28,506⟩]⟩,
    ⟨41, [⟨29,507⟩]⟩, ⟨33, [⟨30,507⟩]⟩,
    ⟨24, [⟨31,508⟩]⟩, ⟨13, [⟨32,508⟩]⟩,
    ⟨0, [⟨33,509⟩]⟩, ⟨0, [⟨35,509⟩]⟩,
    ⟨0, [⟨36,510⟩]⟩, ⟨0, [⟨38,510⟩]⟩,
    ⟨0, [⟨41,510⟩]⟩, ⟨0, [⟨43,510⟩]⟩,
    ⟨0, [⟨46,509⟩]⟩, ⟨0, [⟨49,509⟩]⟩,
    ⟨15, [⟨52,509⟩]⟩, ⟨25, [⟨55,509⟩]⟩,
    ⟨33, [⟨58,508⟩]⟩, ⟨41, [⟨61,508⟩]⟩,
    ⟨49, [⟨63,507⟩]⟩, ⟨57, [⟨0,15⟩, ⟨65,506⟩]⟩,
    ⟨64, [⟨0,28⟩, ⟨65,505⟩]⟩,
    ⟨71, [⟨0,38⟩, ⟨65,505⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row022 : Segment quarter 22 0 512 147217 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment022_000 segment022_032) (Segment.join segment022_064 segment022_096)) (Segment.join (Segment.join segment022_128 segment022_160) (Segment.join segment022_192 segment022_224))) (Segment.join (Segment.join (Segment.join segment022_256 segment022_288) (Segment.join segment022_320 segment022_352)) (Segment.join (Segment.join segment022_384 segment022_416) (Segment.join segment022_448 segment022_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_000 : Segment quarter 23 0 32 20801 :=
  Segment.checked 0 32 20801 [
    ⟨82, [⟨0,48⟩, ⟨48,60⟩, ⟨60,96⟩, ⟨96,503⟩]⟩, ⟨89, [⟨0,48⟩, ⟨48,72⟩, ⟨72,502⟩]⟩,
    ⟨95, [⟨0,72⟩, ⟨72,384⟩, ⟨384,501⟩]⟩, ⟨102, [⟨0,96⟩, ⟨96,500⟩]⟩,
    ⟨109, [⟨0,96⟩, ⟨96,499⟩]⟩, ⟨115, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨128, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨141, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨147, [⟨0,96⟩, ⟨96,384⟩, ⟨384,489⟩]⟩, ⟨153, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩,
    ⟨159, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩, ⟨165, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩,
    ⟨171, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩, ⟨176, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩,
    ⟨182, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩, ⟨187, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,438⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_032 : Segment quarter 23 32 64 20636 :=
  Segment.checked 32 64 20636 [
    ⟨252, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,383⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,366⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,348⟩]⟩, ⟨276, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨275, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨273, [⟨0,333⟩]⟩,
    ⟨271, [⟨0,328⟩]⟩, ⟨269, [⟨0,323⟩]⟩,
    ⟨267, [⟨0,318⟩]⟩, ⟨264, [⟨0,313⟩]⟩,
    ⟨262, [⟨0,308⟩]⟩,
    ⟨259, [⟨0,303⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_064 : Segment quarter 23 64 96 10631 :=
  Segment.checked 64 96 10631 [
    ⟨256, [⟨0,297⟩]⟩, ⟨252, [⟨0,292⟩]⟩,
    ⟨249, [⟨0,286⟩]⟩, ⟨245, [⟨0,281⟩]⟩,
    ⟨241, [⟨0,275⟩]⟩, ⟨237, [⟨0,269⟩]⟩,
    ⟨232, [⟨0,263⟩]⟩, ⟨227, [⟨0,257⟩]⟩,
    ⟨222, [⟨0,250⟩]⟩, ⟨217, [⟨0,244⟩]⟩,
    ⟨212, [⟨0,237⟩]⟩, ⟨206, [⟨0,231⟩]⟩,
    ⟨200, [⟨0,224⟩]⟩, ⟨194, [⟨0,216⟩]⟩,
    ⟨187, [⟨0,209⟩]⟩, ⟨180, [⟨0,201⟩]⟩,
    ⟨173, [⟨0,193⟩]⟩, ⟨166, [⟨0,185⟩]⟩,
    ⟨158, [⟨0,176⟩]⟩, ⟨149, [⟨0,167⟩]⟩,
    ⟨140, [⟨0,157⟩]⟩, ⟨131, [⟨0,147⟩]⟩,
    ⟨120, [⟨0,135⟩]⟩, ⟨109, [⟨0,123⟩]⟩,
    ⟨97, [⟨0,109⟩]⟩, ⟨83, [⟨0,93⟩]⟩,
    ⟨66, [⟨0,74⟩]⟩, ⟨43, [⟨0,48⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_096 : Segment quarter 23 96 128 3717 :=
  Segment.checked 96 128 3717 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨211,260⟩]⟩, ⟨0, [⟨198,270⟩]⟩,
    ⟨0, [⟨188,277⟩]⟩, ⟨0, [⟨180,283⟩]⟩,
    ⟨0, [⟨172,288⟩]⟩, ⟨0, [⟨165,292⟩]⟩,
    ⟨0, [⟨158,296⟩]⟩, ⟨0, [⟨151,300⟩]⟩,
    ⟨0, [⟨145,303⟩]⟩, ⟨0, [⟨139,306⟩]⟩,
    ⟨0, [⟨133,308⟩]⟩, ⟨0, [⟨128,311⟩]⟩,
    ⟨0, [⟨123,313⟩]⟩, ⟨0, [⟨117,315⟩]⟩,
    ⟨0, [⟨112,316⟩]⟩, ⟨0, [⟨107,318⟩]⟩,
    ⟨0, [⟨102,319⟩]⟩, ⟨0, [⟨98,321⟩]⟩,
    ⟨0, [⟨93,322⟩]⟩, ⟨0, [⟨88,323⟩]⟩,
    ⟨0, [⟨84,324⟩]⟩,
    ⟨0, [⟨80,324⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_128 : Segment quarter 23 128 160 9266 :=
  Segment.checked 128 160 9266 [
    ⟨0, [⟨76,325⟩]⟩, ⟨0, [⟨71,325⟩]⟩,
    ⟨0, [⟨67,326⟩]⟩, ⟨0, [⟨63,326⟩]⟩,
    ⟨0, [⟨60,326⟩]⟩, ⟨0, [⟨56,326⟩]⟩,
    ⟨0, [⟨52,325⟩]⟩, ⟨0, [⟨49,325⟩]⟩,
    ⟨0, [⟨45,325⟩]⟩, ⟨0, [⟨42,324⟩]⟩,
    ⟨0, [⟨39,323⟩]⟩, ⟨0, [⟨35,322⟩]⟩,
    ⟨0, [⟨32,321⟩]⟩, ⟨0, [⟨29,320⟩]⟩,
    ⟨0, [⟨27,319⟩]⟩, ⟨0, [⟨24,318⟩]⟩,
    ⟨0, [⟨21,317⟩]⟩, ⟨0, [⟨19,315⟩]⟩,
    ⟨0, [⟨17,313⟩]⟩, ⟨0, [⟨15,312⟩]⟩,
    ⟨0, [⟨13,310⟩]⟩, ⟨0, [⟨12,308⟩]⟩,
    ⟨0, [⟨10,306⟩]⟩, ⟨0, [⟨9,304⟩]⟩,
    ⟨0, [⟨9,302⟩]⟩, ⟨0, [⟨8,299⟩]⟩,
    ⟨0, [⟨8,297⟩]⟩, ⟨0, [⟨8,294⟩]⟩,
    ⟨31, [⟨8,291⟩]⟩, ⟨49, [⟨8,288⟩]⟩,
    ⟨62, [⟨8,285⟩]⟩,
    ⟨72, [⟨7,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_160 : Segment quarter 23 160 192 10173 :=
  Segment.checked 160 192 10173 [
    ⟨81, [⟨7,279⟩]⟩, ⟨88, [⟨5,276⟩]⟩,
    ⟨95, [⟨0,272⟩]⟩, ⟨101, [⟨0,269⟩]⟩,
    ⟨106, [⟨0,265⟩]⟩, ⟨111, [⟨0,261⟩]⟩,
    ⟨115, [⟨0,257⟩]⟩, ⟨119, [⟨0,253⟩]⟩,
    ⟨122, [⟨0,249⟩]⟩, ⟨125, [⟨0,245⟩]⟩,
    ⟨128, [⟨0,240⟩]⟩, ⟨130, [⟨0,235⟩]⟩,
    ⟨132, [⟨0,231⟩]⟩, ⟨133, [⟨0,226⟩]⟩,
    ⟨134, [⟨0,220⟩]⟩, ⟨135, [⟨0,215⟩]⟩,
    ⟨135, [⟨0,210⟩]⟩, ⟨134, [⟨0,204⟩]⟩,
    ⟨133, [⟨0,198⟩]⟩, ⟨132, [⟨0,192⟩]⟩,
    ⟨130, [⟨0,186⟩]⟩, ⟨128, [⟨0,179⟩]⟩,
    ⟨126, [⟨0,172⟩]⟩, ⟨122, [⟨0,165⟩]⟩,
    ⟨119, [⟨0,157⟩]⟩, ⟨115, [⟨0,149⟩]⟩,
    ⟨110, [⟨0,141⟩]⟩, ⟨104, [⟨0,132⟩]⟩,
    ⟨98, [⟨0,122⟩]⟩, ⟨91, [⟨0,111⟩]⟩,
    ⟨83, [⟨0,100⟩]⟩,
    ⟨73, [⟨0,86⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_192 : Segment quarter 23 192 224 257 :=
  Segment.checked 192 224 257 [
    ⟨61, [⟨0,71⟩]⟩, ⟨45, [⟨0,51⟩]⟩,
    ⟨18, [⟨0,11⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment023_224 : Segment quarter 23 224 256 0 :=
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
theorem segment023_256 : Segment quarter 23 256 288 0 :=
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
theorem segment023_288 : Segment quarter 23 288 320 4404 :=
  Segment.checked 288 320 4404 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨35, [⟨0,34⟩]⟩,
    ⟨49, [⟨0,55⟩]⟩, ⟨59, [⟨0,69⟩]⟩,
    ⟨67, [⟨0,82⟩]⟩, ⟨73, [⟨0,92⟩]⟩,
    ⟨79, [⟨0,101⟩]⟩, ⟨83, [⟨0,110⟩]⟩,
    ⟨87, [⟨0,118⟩]⟩, ⟨90, [⟨0,125⟩]⟩,
    ⟨92, [⟨0,132⟩]⟩, ⟨93, [⟨0,139⟩]⟩,
    ⟨94, [⟨0,145⟩]⟩, ⟨95, [⟨0,150⟩]⟩,
    ⟨94, [⟨0,156⟩]⟩, ⟨93, [⟨0,161⟩]⟩,
    ⟨91, [⟨0,166⟩]⟩, ⟨89, [⟨0,171⟩]⟩,
    ⟨86, [⟨0,176⟩]⟩, ⟨82, [⟨0,180⟩]⟩,
    ⟨78, [⟨6,185⟩]⟩,
    ⟨73, [⟨8,189⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_320 : Segment quarter 23 320 352 6358 :=
  Segment.checked 320 352 6358 [
    ⟨67, [⟨9,193⟩]⟩, ⟨60, [⟨10,196⟩]⟩,
    ⟨50, [⟨10,200⟩]⟩, ⟨38, [⟨10,203⟩]⟩,
    ⟨19, [⟨10,206⟩]⟩, ⟨0, [⟨10,210⟩]⟩,
    ⟨0, [⟨10,212⟩]⟩, ⟨0, [⟨10,215⟩]⟩,
    ⟨0, [⟨11,218⟩]⟩, ⟨0, [⟨11,220⟩]⟩,
    ⟨0, [⟨13,222⟩]⟩, ⟨0, [⟨14,224⟩]⟩,
    ⟨0, [⟨16,226⟩]⟩, ⟨0, [⟨18,228⟩]⟩,
    ⟨0, [⟨20,230⟩]⟩, ⟨0, [⟨23,231⟩]⟩,
    ⟨0, [⟨26,233⟩]⟩, ⟨0, [⟨29,234⟩]⟩,
    ⟨0, [⟨32,235⟩]⟩, ⟨0, [⟨35,236⟩]⟩,
    ⟨0, [⟨39,237⟩]⟩, ⟨0, [⟨43,237⟩]⟩,
    ⟨0, [⟨46,238⟩]⟩, ⟨0, [⟨51,238⟩]⟩,
    ⟨0, [⟨55,238⟩]⟩, ⟨0, [⟨59,238⟩]⟩,
    ⟨0, [⟨64,237⟩]⟩, ⟨0, [⟨69,237⟩]⟩,
    ⟨0, [⟨74,236⟩]⟩, ⟨0, [⟨79,234⟩]⟩,
    ⟨0, [⟨85,233⟩]⟩,
    ⟨0, [⟨91,231⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_352 : Segment quarter 23 352 384 675 :=
  Segment.checked 352 384 675 [
    ⟨0, [⟨97,229⟩]⟩, ⟨0, [⟨103,226⟩]⟩,
    ⟨0, [⟨111,223⟩]⟩, ⟨0, [⟨118,219⟩]⟩,
    ⟨0, [⟨127,214⟩]⟩, ⟨0, [⟨137,208⟩]⟩,
    ⟨0, [⟨150,199⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment023_384 : Segment quarter 23 384 416 4291 :=
  Segment.checked 384 416 4291 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,43⟩]⟩,
    ⟨64, [⟨0,73⟩]⟩, ⟨82, [⟨0,94⟩]⟩,
    ⟨97, [⟨0,111⟩]⟩, ⟨110, [⟨0,125⟩]⟩,
    ⟨121, [⟨0,139⟩]⟩, ⟨132, [⟨0,151⟩]⟩,
    ⟨141, [⟨0,162⟩]⟩, ⟨150, [⟨0,172⟩]⟩,
    ⟨159, [⟨0,182⟩]⟩, ⟨166, [⟨0,191⟩]⟩,
    ⟨174, [⟨0,200⟩]⟩, ⟨181, [⟨0,209⟩]⟩,
    ⟨187, [⟨0,217⟩]⟩,
    ⟨194, [⟨0,225⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_416 : Segment quarter 23 416 448 18304 :=
  Segment.checked 416 448 18304 [
    ⟨200, [⟨0,232⟩]⟩, ⟨205, [⟨0,240⟩]⟩,
    ⟨211, [⟨0,247⟩]⟩, ⟨216, [⟨0,254⟩]⟩,
    ⟨220, [⟨0,261⟩]⟩, ⟨225, [⟨0,267⟩]⟩,
    ⟨229, [⟨0,274⟩]⟩, ⟨233, [⟨0,280⟩]⟩,
    ⟨237, [⟨0,286⟩]⟩, ⟨240, [⟨0,292⟩]⟩,
    ⟨243, [⟨0,298⟩]⟩, ⟨246, [⟨0,304⟩]⟩,
    ⟨249, [⟨0,310⟩]⟩, ⟨252, [⟨0,315⟩]⟩,
    ⟨254, [⟨0,321⟩]⟩, ⟨256, [⟨0,326⟩]⟩,
    ⟨258, [⟨0,332⟩]⟩, ⟨260, [⟨0,337⟩]⟩,
    ⟨261, [⟨0,342⟩]⟩, ⟨262, [⟨0,347⟩]⟩,
    ⟨263, [⟨0,352⟩]⟩, ⟨264, [⟨0,357⟩]⟩,
    ⟨265, [⟨0,361⟩]⟩, ⟨265, [⟨0,366⟩]⟩,
    ⟨265, [⟨0,371⟩]⟩, ⟨265, [⟨0,375⟩]⟩,
    ⟨264, [⟨0,380⟩]⟩, ⟨263, [⟨0,384⟩]⟩,
    ⟨263, [⟨0,388⟩]⟩, ⟨261, [⟨0,393⟩]⟩,
    ⟨260, [⟨0,397⟩]⟩,
    ⟨259, [⟨0,401⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_448 : Segment quarter 23 448 480 21021 :=
  Segment.checked 448 480 21021 [
    ⟨257, [⟨0,405⟩]⟩, ⟨255, [⟨0,409⟩]⟩,
    ⟨253, [⟨0,413⟩]⟩, ⟨251, [⟨0,414⟩, ⟨414,416⟩]⟩,
    ⟨249, [⟨0,408⟩, ⟨408,420⟩]⟩, ⟨246, [⟨0,408⟩, ⟨408,424⟩]⟩,
    ⟨243, [⟨0,408⟩, ⟨408,427⟩]⟩, ⟨240, [⟨0,408⟩, ⟨408,431⟩]⟩,
    ⟨237, [⟨0,384⟩, ⟨384,434⟩]⟩, ⟨234, [⟨0,384⟩, ⟨384,437⟩]⟩,
    ⟨231, [⟨0,384⟩, ⟨384,441⟩]⟩, ⟨227, [⟨0,384⟩, ⟨384,444⟩]⟩,
    ⟨223, [⟨0,384⟩, ⟨384,447⟩]⟩, ⟨219, [⟨0,384⟩, ⟨384,450⟩]⟩,
    ⟨215, [⟨0,384⟩, ⟨384,453⟩]⟩, ⟨211, [⟨0,384⟩, ⟨384,456⟩]⟩,
    ⟨207, [⟨0,384⟩, ⟨384,459⟩]⟩, ⟨202, [⟨0,384⟩, ⟨384,461⟩]⟩,
    ⟨198, [⟨0,384⟩, ⟨384,464⟩]⟩, ⟨193, [⟨0,384⟩, ⟨384,467⟩]⟩,
    ⟨188, [⟨0,384⟩, ⟨384,469⟩]⟩, ⟨183, [⟨0,384⟩, ⟨384,472⟩]⟩,
    ⟨178, [⟨0,432⟩, ⟨432,474⟩]⟩, ⟨173, [⟨0,432⟩, ⟨432,476⟩]⟩,
    ⟨167, [⟨0,468⟩, ⟨468,478⟩]⟩, ⟨162, [⟨0,481⟩]⟩,
    ⟨156, [⟨0,483⟩]⟩, ⟨150, [⟨0,485⟩]⟩,
    ⟨144, [⟨0,487⟩]⟩, ⟨138, [⟨0,488⟩]⟩,
    ⟨132, [⟨0,490⟩]⟩,
    ⟨126, [⟨0,492⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment023_480 : Segment quarter 23 480 512 16695 :=
  Segment.checked 480 512 16695 [
    ⟨120, [⟨0,494⟩]⟩, ⟨114, [⟨0,495⟩]⟩,
    ⟨107, [⟨0,497⟩]⟩, ⟨101, [⟨0,498⟩]⟩,
    ⟨94, [⟨0,499⟩]⟩, ⟨87, [⟨0,500⟩]⟩,
    ⟨80, [⟨0,502⟩]⟩, ⟨73, [⟨1,503⟩]⟩,
    ⟨66, [⟨19,504⟩]⟩, ⟨59, [⟨24,505⟩]⟩,
    ⟨52, [⟨26,505⟩]⟩, ⟨44, [⟨28,506⟩]⟩,
    ⟨36, [⟨29,507⟩]⟩, ⟨27, [⟨30,508⟩]⟩,
    ⟨18, [⟨31,508⟩]⟩, ⟨0, [⟨32,509⟩]⟩,
    ⟨0, [⟨33,509⟩]⟩, ⟨0, [⟨35,509⟩]⟩,
    ⟨0, [⟨37,509⟩]⟩, ⟨0, [⟨39,510⟩]⟩,
    ⟨0, [⟨42,510⟩]⟩, ⟨0, [⟨45,509⟩]⟩,
    ⟨0, [⟨48,509⟩]⟩, ⟨5, [⟨51,509⟩]⟩,
    ⟨19, [⟨54,509⟩]⟩, ⟨29, [⟨57,508⟩]⟩,
    ⟨37, [⟨60,508⟩]⟩, ⟨45, [⟨62,507⟩]⟩,
    ⟨53, [⟨0,6⟩, ⟨65,506⟩]⟩, ⟨60, [⟨0,23⟩, ⟨66,506⟩]⟩,
    ⟨67, [⟨0,33⟩, ⟨66,505⟩]⟩,
    ⟨75, [⟨0,43⟩, ⟨65,504⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row023 : Segment quarter 23 0 512 147229 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment023_000 segment023_032) (Segment.join segment023_064 segment023_096)) (Segment.join (Segment.join segment023_128 segment023_160) (Segment.join segment023_192 segment023_224))) (Segment.join (Segment.join (Segment.join segment023_256 segment023_288) (Segment.join segment023_320 segment023_352)) (Segment.join (Segment.join segment023_384 segment023_416) (Segment.join segment023_448 segment023_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(16:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+16
  have hk0 : 16 ≤ k := by dsimp [k]; omega
  have hk1 : k < 24 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row016,by decide⟩
    · exact ⟨_,row017,by decide⟩
    · exact ⟨_,row018,by decide⟩
    · exact ⟨_,row019,by decide⟩
    · exact ⟨_,row020,by decide⟩
    · exact ⟨_,row021,by decide⟩
    · exact ⟨_,row022,by decide⟩
    · exact ⟨_,row023,by decide⟩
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

