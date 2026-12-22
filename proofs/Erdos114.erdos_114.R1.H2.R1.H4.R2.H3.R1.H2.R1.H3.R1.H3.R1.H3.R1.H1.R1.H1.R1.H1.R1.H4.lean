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
theorem segment024_000 : Segment quarter 24 0 32 20847 :=
  Segment.checked 0 32 20847 [
    ⟨85, [⟨0,48⟩, ⟨48,72⟩, ⟨72,502⟩]⟩, ⟨92, [⟨0,72⟩, ⟨72,501⟩]⟩,
    ⟨99, [⟨0,48⟩, ⟨48,96⟩, ⟨96,500⟩]⟩, ⟨106, [⟨0,96⟩, ⟨96,499⟩]⟩,
    ⟨112, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨119, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨125, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨138, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨144, [⟨0,96⟩, ⟨96,384⟩, ⟨384,490⟩]⟩,
    ⟨150, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩, ⟨156, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩,
    ⟨162, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩, ⟨168, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩,
    ⟨174, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩, ⟨179, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩,
    ⟨185, [⟨0,192⟩, ⟨192,476⟩]⟩, ⟨190, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨205, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,436⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_032 : Segment quarter 24 32 64 20578 :=
  Segment.checked 32 64 20578 [
    ⟨254, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,404⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,385⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,381⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨276, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨274, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨272, [⟨0,331⟩]⟩,
    ⟨271, [⟨0,326⟩]⟩, ⟨268, [⟨0,321⟩]⟩,
    ⟨266, [⟨0,316⟩]⟩, ⟨263, [⟨0,311⟩]⟩,
    ⟨261, [⟨0,305⟩]⟩,
    ⟨258, [⟨0,300⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_064 : Segment quarter 24 64 96 10414 :=
  Segment.checked 64 96 10414 [
    ⟨254, [⟨0,295⟩]⟩, ⟨251, [⟨0,289⟩]⟩,
    ⟨247, [⟨0,284⟩]⟩, ⟨243, [⟨0,278⟩]⟩,
    ⟨239, [⟨0,272⟩]⟩, ⟨235, [⟨0,266⟩]⟩,
    ⟨230, [⟨0,260⟩]⟩, ⟨225, [⟨0,254⟩]⟩,
    ⟨220, [⟨0,247⟩]⟩, ⟨215, [⟨0,241⟩]⟩,
    ⟨210, [⟨0,234⟩]⟩, ⟨204, [⟨0,227⟩]⟩,
    ⟨198, [⟨0,220⟩]⟩, ⟨191, [⟨0,213⟩]⟩,
    ⟨185, [⟨0,206⟩]⟩, ⟨178, [⟨0,198⟩]⟩,
    ⟨170, [⟨0,190⟩]⟩, ⟨162, [⟨0,181⟩]⟩,
    ⟨154, [⟨0,172⟩]⟩, ⟨146, [⟨0,163⟩]⟩,
    ⟨136, [⟨0,153⟩]⟩, ⟨127, [⟨0,142⟩]⟩,
    ⟨116, [⟨0,130⟩]⟩, ⟨104, [⟨0,117⟩]⟩,
    ⟨91, [⟨0,103⟩]⟩, ⟨76, [⟨0,86⟩]⟩,
    ⟨58, [⟨0,65⟩]⟩, ⟨30, [⟨0,33⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_096 : Segment quarter 24 96 128 3966 :=
  Segment.checked 96 128 3966 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨212,261⟩]⟩,
    ⟨0, [⟨199,271⟩]⟩, ⟨0, [⟨189,278⟩]⟩,
    ⟨0, [⟨181,284⟩]⟩, ⟨0, [⟨173,289⟩]⟩,
    ⟨0, [⟨166,294⟩]⟩, ⟨0, [⟨159,297⟩]⟩,
    ⟨0, [⟨153,301⟩]⟩, ⟨0, [⟨146,304⟩]⟩,
    ⟨0, [⟨140,307⟩]⟩, ⟨0, [⟨135,310⟩]⟩,
    ⟨0, [⟨129,312⟩]⟩, ⟨0, [⟨124,314⟩]⟩,
    ⟨0, [⟨119,316⟩]⟩, ⟨0, [⟨113,318⟩]⟩,
    ⟨0, [⟨108,319⟩]⟩, ⟨0, [⟨104,321⟩]⟩,
    ⟨0, [⟨99,322⟩]⟩, ⟨0, [⟨94,323⟩]⟩,
    ⟨0, [⟨90,324⟩]⟩, ⟨0, [⟨85,325⟩]⟩,
    ⟨0, [⟨81,326⟩]⟩,
    ⟨0, [⟨77,326⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_128 : Segment quarter 24 128 160 9390 :=
  Segment.checked 128 160 9390 [
    ⟨0, [⟨73,327⟩]⟩, ⟨0, [⟨68,327⟩]⟩,
    ⟨0, [⟨65,328⟩]⟩, ⟨0, [⟨61,328⟩]⟩,
    ⟨0, [⟨57,327⟩]⟩, ⟨0, [⟨53,327⟩]⟩,
    ⟨0, [⟨50,327⟩]⟩, ⟨0, [⟨46,326⟩]⟩,
    ⟨0, [⟨43,326⟩]⟩, ⟨0, [⟨39,325⟩]⟩,
    ⟨0, [⟨36,324⟩]⟩, ⟨0, [⟨33,323⟩]⟩,
    ⟨0, [⟨30,322⟩]⟩, ⟨0, [⟨28,321⟩]⟩,
    ⟨0, [⟨25,320⟩]⟩, ⟨0, [⟨22,319⟩]⟩,
    ⟨0, [⟨20,317⟩]⟩, ⟨0, [⟨18,316⟩]⟩,
    ⟨0, [⟨16,314⟩]⟩, ⟨0, [⟨14,312⟩]⟩,
    ⟨0, [⟨12,310⟩]⟩, ⟨0, [⟨11,308⟩]⟩,
    ⟨0, [⟨10,306⟩]⟩, ⟨0, [⟨9,304⟩]⟩,
    ⟨0, [⟨8,302⟩]⟩, ⟨0, [⟨8,299⟩]⟩,
    ⟨0, [⟨8,297⟩]⟩, ⟨21, [⟨8,294⟩]⟩,
    ⟨44, [⟨8,291⟩]⟩, ⟨58, [⟨8,288⟩]⟩,
    ⟨69, [⟨8,285⟩]⟩,
    ⟨78, [⟨7,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_160 : Segment quarter 24 160 192 10138 :=
  Segment.checked 160 192 10138 [
    ⟨86, [⟨5,279⟩]⟩, ⟨93, [⟨0,275⟩]⟩,
    ⟨99, [⟨0,272⟩]⟩, ⟨105, [⟨0,268⟩]⟩,
    ⟨110, [⟨0,264⟩]⟩, ⟨114, [⟨0,260⟩]⟩,
    ⟨118, [⟨0,256⟩]⟩, ⟨122, [⟨0,252⟩]⟩,
    ⟨125, [⟨0,248⟩]⟩, ⟨127, [⟨0,244⟩]⟩,
    ⟨130, [⟨0,239⟩]⟩, ⟨132, [⟨0,234⟩]⟩,
    ⟨133, [⟨0,229⟩]⟩, ⟨134, [⟨0,224⟩]⟩,
    ⟨135, [⟨0,219⟩]⟩, ⟨136, [⟨0,214⟩]⟩,
    ⟨135, [⟨0,208⟩]⟩, ⟨135, [⟨0,202⟩]⟩,
    ⟨134, [⟨0,196⟩]⟩, ⟨132, [⟨0,190⟩]⟩,
    ⟨130, [⟨0,183⟩]⟩, ⟨128, [⟨0,177⟩]⟩,
    ⟨125, [⟨0,170⟩]⟩, ⟨121, [⟨0,162⟩]⟩,
    ⟨118, [⟨0,154⟩]⟩, ⟨113, [⟨0,146⟩]⟩,
    ⟨108, [⟨0,137⟩]⟩, ⟨102, [⟨0,128⟩]⟩,
    ⟨96, [⟨0,118⟩]⟩, ⟨88, [⟨0,107⟩]⟩,
    ⟨79, [⟨0,95⟩]⟩,
    ⟨69, [⟨0,81⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_192 : Segment quarter 24 192 224 196 :=
  Segment.checked 192 224 196 [
    ⟨55, [⟨0,64⟩]⟩, ⟨37, [⟨0,40⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment024_224 : Segment quarter 24 224 256 0 :=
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
theorem segment024_256 : Segment quarter 24 256 288 0 :=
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
theorem segment024_288 : Segment quarter 24 288 320 4464 :=
  Segment.checked 288 320 4464 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨21, [⟨0,3⟩]⟩, ⟨41, [⟨0,43⟩]⟩,
    ⟨53, [⟨0,61⟩]⟩, ⟨62, [⟨0,74⟩]⟩,
    ⟨69, [⟨0,85⟩]⟩, ⟨75, [⟨0,95⟩]⟩,
    ⟨80, [⟨0,104⟩]⟩, ⟨84, [⟨0,113⟩]⟩,
    ⟨87, [⟨0,120⟩]⟩, ⟨90, [⟨0,127⟩]⟩,
    ⟨92, [⟨0,134⟩]⟩, ⟨93, [⟨0,140⟩]⟩,
    ⟨94, [⟨0,146⟩]⟩, ⟨93, [⟨0,152⟩]⟩,
    ⟨92, [⟨0,157⟩]⟩, ⟨91, [⟨0,163⟩]⟩,
    ⟨89, [⟨0,168⟩]⟩, ⟨86, [⟨0,172⟩]⟩,
    ⟨83, [⟨0,177⟩]⟩, ⟨79, [⟨5,181⟩]⟩,
    ⟨74, [⟨8,185⟩]⟩,
    ⟨69, [⟨9,189⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_320 : Segment quarter 24 320 352 6210 :=
  Segment.checked 320 352 6210 [
    ⟨62, [⟨10,193⟩]⟩, ⟨54, [⟨10,197⟩]⟩,
    ⟨43, [⟨10,200⟩]⟩, ⟨27, [⟨10,203⟩]⟩,
    ⟨0, [⟨10,207⟩]⟩, ⟨0, [⟨10,210⟩]⟩,
    ⟨0, [⟨10,212⟩]⟩, ⟨0, [⟨11,215⟩]⟩,
    ⟨0, [⟨11,217⟩]⟩, ⟨0, [⟨12,220⟩]⟩,
    ⟨0, [⟨14,222⟩]⟩, ⟨0, [⟨15,224⟩]⟩,
    ⟨0, [⟨17,226⟩]⟩, ⟨0, [⟨20,227⟩]⟩,
    ⟨0, [⟨22,229⟩]⟩, ⟨0, [⟨25,230⟩]⟩,
    ⟨0, [⟨28,232⟩]⟩, ⟨0, [⟨31,233⟩]⟩,
    ⟨0, [⟨34,234⟩]⟩, ⟨0, [⟨38,235⟩]⟩,
    ⟨0, [⟨42,235⟩]⟩, ⟨0, [⟨45,236⟩]⟩,
    ⟨0, [⟨49,236⟩]⟩, ⟨0, [⟨54,236⟩]⟩,
    ⟨0, [⟨58,236⟩]⟩, ⟨0, [⟨63,235⟩]⟩,
    ⟨0, [⟨68,235⟩]⟩, ⟨0, [⟨73,234⟩]⟩,
    ⟨0, [⟨78,233⟩]⟩, ⟨0, [⟨83,231⟩]⟩,
    ⟨0, [⟨89,229⟩]⟩,
    ⟨0, [⟨95,227⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_352 : Segment quarter 24 352 384 539 :=
  Segment.checked 352 384 539 [
    ⟨0, [⟨102,224⟩]⟩, ⟨0, [⟨109,221⟩]⟩,
    ⟨0, [⟨117,217⟩]⟩, ⟨0, [⟨126,213⟩]⟩,
    ⟨0, [⟨136,206⟩]⟩, ⟨0, [⟨149,197⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment024_384 : Segment quarter 24 384 416 4440 :=
  Segment.checked 384 416 4440 [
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
    ⟨102, [⟨0,117⟩]⟩, ⟨115, [⟨0,131⟩]⟩,
    ⟨126, [⟨0,144⟩]⟩, ⟨136, [⟨0,155⟩]⟩,
    ⟨145, [⟨0,166⟩]⟩, ⟨154, [⟨0,176⟩]⟩,
    ⟨162, [⟨0,186⟩]⟩, ⟨169, [⟨0,195⟩]⟩,
    ⟨177, [⟨0,204⟩]⟩, ⟨184, [⟨0,212⟩]⟩,
    ⟨190, [⟨0,220⟩]⟩,
    ⟨196, [⟨0,228⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_416 : Segment quarter 24 416 448 18398 :=
  Segment.checked 416 448 18398 [
    ⟨202, [⟨0,235⟩]⟩, ⟨207, [⟨0,243⟩]⟩,
    ⟨213, [⟨0,250⟩]⟩, ⟨217, [⟨0,257⟩]⟩,
    ⟨222, [⟨0,264⟩]⟩, ⟨226, [⟨0,270⟩]⟩,
    ⟨231, [⟨0,277⟩]⟩, ⟨234, [⟨0,283⟩]⟩,
    ⟨238, [⟨0,289⟩]⟩, ⟨241, [⟨0,295⟩]⟩,
    ⟨245, [⟨0,301⟩]⟩, ⟨247, [⟨0,307⟩]⟩,
    ⟨250, [⟨0,312⟩]⟩, ⟨253, [⟨0,318⟩]⟩,
    ⟨255, [⟨0,323⟩]⟩, ⟨257, [⟨0,329⟩]⟩,
    ⟨259, [⟨0,334⟩]⟩, ⟨260, [⟨0,339⟩]⟩,
    ⟨261, [⟨0,344⟩]⟩, ⟨263, [⟨0,349⟩]⟩,
    ⟨263, [⟨0,354⟩]⟩, ⟨264, [⟨0,359⟩]⟩,
    ⟨264, [⟨0,364⟩]⟩, ⟨265, [⟨0,368⟩]⟩,
    ⟨264, [⟨0,373⟩]⟩, ⟨264, [⟨0,377⟩]⟩,
    ⟨263, [⟨0,382⟩]⟩, ⟨263, [⟨0,386⟩]⟩,
    ⟨262, [⟨0,390⟩]⟩, ⟨260, [⟨0,394⟩]⟩,
    ⟨259, [⟨0,399⟩]⟩,
    ⟨258, [⟨0,403⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_448 : Segment quarter 24 448 480 20982 :=
  Segment.checked 448 480 20982 [
    ⟨256, [⟨0,407⟩]⟩, ⟨254, [⟨0,410⟩]⟩,
    ⟨252, [⟨0,414⟩]⟩, ⟨249, [⟨0,418⟩]⟩,
    ⟨247, [⟨0,408⟩, ⟨408,422⟩]⟩, ⟨244, [⟨0,408⟩, ⟨408,425⟩]⟩,
    ⟨241, [⟨0,408⟩, ⟨408,429⟩]⟩, ⟨238, [⟨0,384⟩, ⟨384,432⟩]⟩,
    ⟨235, [⟨0,384⟩, ⟨384,436⟩]⟩, ⟨232, [⟨0,384⟩, ⟨384,439⟩]⟩,
    ⟨228, [⟨0,384⟩, ⟨384,442⟩]⟩, ⟨225, [⟨0,384⟩, ⟨384,445⟩]⟩,
    ⟨221, [⟨0,384⟩, ⟨384,448⟩]⟩, ⟨217, [⟨0,384⟩, ⟨384,451⟩]⟩,
    ⟨213, [⟨0,384⟩, ⟨384,454⟩]⟩, ⟨209, [⟨0,384⟩, ⟨384,457⟩]⟩,
    ⟨204, [⟨0,384⟩, ⟨384,460⟩]⟩, ⟨200, [⟨0,384⟩, ⟨384,463⟩]⟩,
    ⟨195, [⟨0,384⟩, ⟨384,465⟩]⟩, ⟨190, [⟨0,432⟩, ⟨432,468⟩]⟩,
    ⟨185, [⟨0,432⟩, ⟨432,470⟩]⟩, ⟨180, [⟨0,456⟩, ⟨456,473⟩]⟩,
    ⟨175, [⟨0,475⟩]⟩, ⟨170, [⟨0,477⟩]⟩,
    ⟨164, [⟨0,479⟩]⟩, ⟨159, [⟨0,482⟩]⟩,
    ⟨153, [⟨0,484⟩]⟩, ⟨147, [⟨0,486⟩]⟩,
    ⟨141, [⟨0,487⟩]⟩, ⟨135, [⟨0,489⟩]⟩,
    ⟨129, [⟨0,491⟩]⟩,
    ⟨123, [⟨0,493⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment024_480 : Segment quarter 24 480 512 16653 :=
  Segment.checked 480 512 16653 [
    ⟨116, [⟨0,494⟩]⟩, ⟨110, [⟨0,496⟩]⟩,
    ⟨103, [⟨0,497⟩]⟩, ⟨97, [⟨0,498⟩]⟩,
    ⟨90, [⟨0,500⟩]⟩, ⟨83, [⟨0,501⟩]⟩,
    ⟨76, [⟨0,502⟩]⟩, ⟨69, [⟨15,503⟩]⟩,
    ⟨62, [⟨21,504⟩]⟩, ⟨55, [⟨25,505⟩]⟩,
    ⟨47, [⟨27,506⟩]⟩, ⟨39, [⟨28,506⟩]⟩,
    ⟨31, [⟨29,507⟩]⟩, ⟨22, [⟨30,508⟩]⟩,
    ⟨8, [⟨31,508⟩]⟩, ⟨0, [⟨32,509⟩]⟩,
    ⟨0, [⟨34,509⟩]⟩, ⟨0, [⟨35,509⟩]⟩,
    ⟨0, [⟨37,509⟩]⟩, ⟨0, [⟨40,509⟩]⟩,
    ⟨0, [⟨43,509⟩]⟩, ⟨0, [⟨46,509⟩]⟩,
    ⟨0, [⟨49,509⟩]⟩, ⟨13, [⟨52,509⟩]⟩,
    ⟨24, [⟨56,508⟩]⟩, ⟨33, [⟨59,508⟩]⟩,
    ⟨41, [⟨62,507⟩]⟩, ⟨49, [⟨64,507⟩]⟩,
    ⟨56, [⟨0,17⟩, ⟨66,506⟩]⟩, ⟨64, [⟨0,28⟩, ⟨67,505⟩]⟩,
    ⟨71, [⟨0,38⟩, ⟨67,504⟩]⟩,
    ⟨78, [⟨0,49⟩, ⟨65,503⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row024 : Segment quarter 24 0 512 147215 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment024_000 segment024_032) (Segment.join segment024_064 segment024_096)) (Segment.join (Segment.join segment024_128 segment024_160) (Segment.join segment024_192 segment024_224))) (Segment.join (Segment.join (Segment.join segment024_256 segment024_288) (Segment.join segment024_320 segment024_352)) (Segment.join (Segment.join segment024_384 segment024_416) (Segment.join segment024_448 segment024_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_000 : Segment quarter 25 0 32 20897 :=
  Segment.checked 0 32 20897 [
    ⟨89, [⟨0,48⟩, ⟨48,72⟩, ⟨72,502⟩]⟩, ⟨95, [⟨0,72⟩, ⟨72,192⟩, ⟨192,501⟩]⟩,
    ⟨102, [⟨0,48⟩, ⟨48,96⟩, ⟨96,499⟩]⟩, ⟨109, [⟨0,96⟩, ⟨96,498⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨122, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,492⟩]⟩,
    ⟨141, [⟨0,96⟩, ⟨96,384⟩, ⟨384,491⟩]⟩, ⟨147, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩,
    ⟨153, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩, ⟨159, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩,
    ⟨165, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩, ⟨171, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩,
    ⟨177, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩, ⟨182, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩,
    ⟨187, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨193, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,434⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_032 : Segment quarter 25 32 64 20517 :=
  Segment.checked 32 64 20517 [
    ⟨255, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,402⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,357⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨275, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨274, [⟨0,333⟩]⟩, ⟨272, [⟨0,328⟩]⟩,
    ⟨270, [⟨0,324⟩]⟩, ⟨268, [⟨0,318⟩]⟩,
    ⟨265, [⟨0,313⟩]⟩, ⟨262, [⟨0,308⟩]⟩,
    ⟨259, [⟨0,303⟩]⟩,
    ⟨256, [⟨0,298⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_064 : Segment quarter 25 64 96 10155 :=
  Segment.checked 64 96 10155 [
    ⟨253, [⟨0,292⟩]⟩, ⟨249, [⟨0,287⟩]⟩,
    ⟨246, [⟨0,281⟩]⟩, ⟨242, [⟨0,275⟩]⟩,
    ⟨237, [⟨0,269⟩]⟩, ⟨233, [⟨0,263⟩]⟩,
    ⟨228, [⟨0,257⟩]⟩, ⟨223, [⟨0,251⟩]⟩,
    ⟨218, [⟨0,245⟩]⟩, ⟨213, [⟨0,238⟩]⟩,
    ⟨207, [⟨0,231⟩]⟩, ⟨201, [⟨0,224⟩]⟩,
    ⟨195, [⟨0,217⟩]⟩, ⟨189, [⟨0,210⟩]⟩,
    ⟨182, [⟨0,202⟩]⟩, ⟨175, [⟨0,194⟩]⟩,
    ⟨167, [⟨0,186⟩]⟩, ⟨159, [⟨0,177⟩]⟩,
    ⟨151, [⟨0,168⟩]⟩, ⟨142, [⟨0,159⟩]⟩,
    ⟨132, [⟨0,148⟩]⟩, ⟨122, [⟨0,137⟩]⟩,
    ⟨111, [⟨0,125⟩]⟩, ⟨99, [⟨0,112⟩]⟩,
    ⟨86, [⟨0,97⟩]⟩, ⟨69, [⟨0,78⟩]⟩,
    ⟨49, [⟨0,54⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_096 : Segment quarter 25 96 128 4221 :=
  Segment.checked 96 128 4221 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨213,262⟩]⟩, ⟨0, [⟨201,272⟩]⟩,
    ⟨0, [⟨191,279⟩]⟩, ⟨0, [⟨182,285⟩]⟩,
    ⟨0, [⟨174,290⟩]⟩, ⟨0, [⟨167,295⟩]⟩,
    ⟨0, [⟨160,299⟩]⟩, ⟨0, [⟨154,302⟩]⟩,
    ⟨0, [⟨148,305⟩]⟩, ⟨0, [⟨142,308⟩]⟩,
    ⟨0, [⟨136,311⟩]⟩, ⟨0, [⟨130,313⟩]⟩,
    ⟨0, [⟨125,315⟩]⟩, ⟨0, [⟨120,317⟩]⟩,
    ⟨0, [⟨115,319⟩]⟩, ⟨0, [⟨110,321⟩]⟩,
    ⟨0, [⟨105,322⟩]⟩, ⟨0, [⟨100,324⟩]⟩,
    ⟨0, [⟨95,325⟩]⟩, ⟨0, [⟨91,326⟩]⟩,
    ⟨0, [⟨86,327⟩]⟩, ⟨0, [⟨82,327⟩]⟩,
    ⟨0, [⟨78,328⟩]⟩,
    ⟨0, [⟨74,328⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_128 : Segment quarter 25 128 160 9510 :=
  Segment.checked 128 160 9510 [
    ⟨0, [⟨70,329⟩]⟩, ⟨0, [⟨66,329⟩]⟩,
    ⟨0, [⟨62,329⟩]⟩, ⟨0, [⟨58,329⟩]⟩,
    ⟨0, [⟨54,329⟩]⟩, ⟨0, [⟨51,329⟩]⟩,
    ⟨0, [⟨47,328⟩]⟩, ⟨0, [⟨44,328⟩]⟩,
    ⟨0, [⟨40,327⟩]⟩, ⟨0, [⟨37,326⟩]⟩,
    ⟨0, [⟨34,325⟩]⟩, ⟨0, [⟨31,324⟩]⟩,
    ⟨0, [⟨28,323⟩]⟩, ⟨0, [⟨26,322⟩]⟩,
    ⟨0, [⟨23,321⟩]⟩, ⟨0, [⟨21,319⟩]⟩,
    ⟨0, [⟨18,318⟩]⟩, ⟨0, [⟨16,316⟩]⟩,
    ⟨0, [⟨14,314⟩]⟩, ⟨0, [⟨13,313⟩]⟩,
    ⟨0, [⟨11,311⟩]⟩, ⟨0, [⟨10,309⟩]⟩,
    ⟨0, [⟨9,306⟩]⟩, ⟨0, [⟨9,304⟩]⟩,
    ⟨0, [⟨8,302⟩]⟩, ⟨0, [⟨8,299⟩]⟩,
    ⟨0, [⟨8,297⟩]⟩, ⟨38, [⟨8,294⟩]⟩,
    ⟨54, [⟨8,291⟩]⟩, ⟨66, [⟨8,288⟩]⟩,
    ⟨75, [⟨7,285⟩]⟩,
    ⟨84, [⟨6,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_160 : Segment quarter 25 160 192 10096 :=
  Segment.checked 160 192 10096 [
    ⟨91, [⟨3,278⟩]⟩, ⟨98, [⟨0,275⟩]⟩,
    ⟨103, [⟨0,271⟩]⟩, ⟨109, [⟨0,267⟩]⟩,
    ⟨113, [⟨0,264⟩]⟩, ⟨117, [⟨0,260⟩]⟩,
    ⟨121, [⟨0,256⟩]⟩, ⟨124, [⟨0,251⟩]⟩,
    ⟨127, [⟨0,247⟩]⟩, ⟨130, [⟨0,242⟩]⟩,
    ⟨132, [⟨0,238⟩]⟩, ⟨133, [⟨0,233⟩]⟩,
    ⟨135, [⟨0,228⟩]⟩, ⟨136, [⟨0,223⟩]⟩,
    ⟨136, [⟨0,217⟩]⟩, ⟨136, [⟨0,212⟩]⟩,
    ⟨136, [⟨0,206⟩]⟩, ⟨135, [⟨0,200⟩]⟩,
    ⟨134, [⟨0,194⟩]⟩, ⟨132, [⟨0,188⟩]⟩,
    ⟨130, [⟨0,181⟩]⟩, ⟨127, [⟨0,174⟩]⟩,
    ⟨124, [⟨0,167⟩]⟩, ⟨120, [⟨0,160⟩]⟩,
    ⟨116, [⟨0,152⟩]⟩, ⟨112, [⟨0,143⟩]⟩,
    ⟨106, [⟨0,134⟩]⟩, ⟨100, [⟨0,125⟩]⟩,
    ⟨93, [⟨0,114⟩]⟩, ⟨85, [⟨0,103⟩]⟩,
    ⟨76, [⟨0,90⟩]⟩,
    ⟨64, [⟨0,75⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_192 : Segment quarter 25 192 224 156 :=
  Segment.checked 192 224 156 [
    ⟨49, [⟨0,56⟩]⟩, ⟨26, [⟨0,25⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment025_224 : Segment quarter 25 224 256 0 :=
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
theorem segment025_256 : Segment quarter 25 256 288 0 :=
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
theorem segment025_288 : Segment quarter 25 288 320 4536 :=
  Segment.checked 288 320 4536 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,27⟩]⟩, ⟨46, [⟨0,50⟩]⟩,
    ⟨57, [⟨0,66⟩]⟩, ⟨65, [⟨0,78⟩]⟩,
    ⟨71, [⟨0,89⟩]⟩, ⟨77, [⟨0,99⟩]⟩,
    ⟨81, [⟨0,107⟩]⟩, ⟨85, [⟨0,115⟩]⟩,
    ⟨88, [⟨0,123⟩]⟩, ⟨90, [⟨0,129⟩]⟩,
    ⟨92, [⟨0,136⟩]⟩, ⟨93, [⟨0,142⟩]⟩,
    ⟨93, [⟨0,148⟩]⟩, ⟨92, [⟨0,154⟩]⟩,
    ⟨91, [⟨0,159⟩]⟩, ⟨89, [⟨0,164⟩]⟩,
    ⟨87, [⟨0,169⟩]⟩, ⟨84, [⟨0,173⟩]⟩,
    ⟨80, [⟨4,178⟩]⟩, ⟨76, [⟨7,182⟩]⟩,
    ⟨70, [⟨9,186⟩]⟩,
    ⟨64, [⟨10,190⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_320 : Segment quarter 25 320 352 6049 :=
  Segment.checked 320 352 6049 [
    ⟨56, [⟨10,194⟩]⟩, ⟨47, [⟨10,197⟩]⟩,
    ⟨33, [⟨10,200⟩]⟩, ⟨0, [⟨10,204⟩]⟩,
    ⟨0, [⟨10,207⟩]⟩, ⟨0, [⟨10,210⟩]⟩,
    ⟨0, [⟨10,212⟩]⟩, ⟨0, [⟨11,215⟩]⟩,
    ⟨0, [⟨12,217⟩]⟩, ⟨0, [⟨13,219⟩]⟩,
    ⟨0, [⟨15,221⟩]⟩, ⟨0, [⟨17,223⟩]⟩,
    ⟨0, [⟨19,225⟩]⟩, ⟨0, [⟨21,227⟩]⟩,
    ⟨0, [⟨24,228⟩]⟩, ⟨0, [⟨27,229⟩]⟩,
    ⟨0, [⟨30,231⟩]⟩, ⟨0, [⟨33,232⟩]⟩,
    ⟨0, [⟨37,232⟩]⟩, ⟨0, [⟨40,233⟩]⟩,
    ⟨0, [⟨44,234⟩]⟩, ⟨0, [⟨48,234⟩]⟩,
    ⟨0, [⟨53,234⟩]⟩, ⟨0, [⟨57,234⟩]⟩,
    ⟨0, [⟨62,233⟩]⟩, ⟨0, [⟨66,233⟩]⟩,
    ⟨0, [⟨71,232⟩]⟩, ⟨0, [⟨77,231⟩]⟩,
    ⟨0, [⟨82,229⟩]⟩, ⟨0, [⟨88,227⟩]⟩,
    ⟨0, [⟨94,225⟩]⟩,
    ⟨0, [⟨101,223⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_352 : Segment quarter 25 352 384 419 :=
  Segment.checked 352 384 419 [
    ⟨0, [⟨108,220⟩]⟩, ⟨0, [⟨116,216⟩]⟩,
    ⟨0, [⟨124,211⟩]⟩, ⟨0, [⟨134,205⟩]⟩,
    ⟨0, [⟨147,196⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment025_384 : Segment quarter 25 384 416 4640 :=
  Segment.checked 384 416 4640 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,35⟩]⟩, ⟨60, [⟨0,68⟩]⟩,
    ⟨79, [⟨0,90⟩]⟩, ⟨94, [⟨0,108⟩]⟩,
    ⟨107, [⟨0,123⟩]⟩, ⟨119, [⟨0,136⟩]⟩,
    ⟨130, [⟨0,148⟩]⟩, ⟨139, [⟨0,160⟩]⟩,
    ⟨149, [⟨0,170⟩]⟩, ⟨157, [⟨0,180⟩]⟩,
    ⟨165, [⟨0,190⟩]⟩, ⟨172, [⟨0,199⟩]⟩,
    ⟨179, [⟨0,207⟩]⟩, ⟨186, [⟨0,215⟩]⟩,
    ⟨192, [⟨0,223⟩]⟩,
    ⟨198, [⟨0,231⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_416 : Segment quarter 25 416 448 18481 :=
  Segment.checked 416 448 18481 [
    ⟨204, [⟨0,239⟩]⟩, ⟨209, [⟨0,246⟩]⟩,
    ⟨214, [⟨0,253⟩]⟩, ⟨219, [⟨0,260⟩]⟩,
    ⟨224, [⟨0,266⟩]⟩, ⟨228, [⟨0,273⟩]⟩,
    ⟨232, [⟨0,279⟩]⟩, ⟨236, [⟨0,285⟩]⟩,
    ⟨239, [⟨0,292⟩]⟩, ⟨242, [⟨0,297⟩]⟩,
    ⟨246, [⟨0,303⟩]⟩, ⟨248, [⟨0,309⟩]⟩,
    ⟨251, [⟨0,315⟩]⟩, ⟨253, [⟨0,320⟩]⟩,
    ⟨255, [⟨0,326⟩]⟩, ⟨257, [⟨0,331⟩]⟩,
    ⟨259, [⟨0,336⟩]⟩, ⟨260, [⟨0,341⟩]⟩,
    ⟨262, [⟨0,346⟩]⟩, ⟨263, [⟨0,351⟩]⟩,
    ⟨263, [⟨0,356⟩]⟩, ⟨264, [⟨0,361⟩]⟩,
    ⟨264, [⟨0,366⟩]⟩, ⟨264, [⟨0,370⟩]⟩,
    ⟨264, [⟨0,375⟩]⟩, ⟨263, [⟨0,379⟩]⟩,
    ⟨263, [⟨0,384⟩]⟩, ⟨262, [⟨0,388⟩]⟩,
    ⟨261, [⟨0,392⟩]⟩, ⟨259, [⟨0,396⟩]⟩,
    ⟨258, [⟨0,400⟩]⟩,
    ⟨256, [⟨0,404⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_448 : Segment quarter 25 448 480 20937 :=
  Segment.checked 448 480 20937 [
    ⟨254, [⟨0,408⟩]⟩, ⟨252, [⟨0,412⟩]⟩,
    ⟨250, [⟨0,416⟩]⟩, ⟨248, [⟨0,420⟩]⟩,
    ⟨245, [⟨0,423⟩]⟩, ⟨243, [⟨0,426⟩, ⟨426,427⟩]⟩,
    ⟨240, [⟨0,426⟩, ⟨426,430⟩]⟩, ⟨237, [⟨0,384⟩, ⟨384,434⟩]⟩,
    ⟨233, [⟨0,384⟩, ⟨384,437⟩]⟩, ⟨230, [⟨0,384⟩, ⟨384,440⟩]⟩,
    ⟨226, [⟨0,384⟩, ⟨384,443⟩]⟩, ⟨223, [⟨0,384⟩, ⟨384,447⟩]⟩,
    ⟨219, [⟨0,384⟩, ⟨384,450⟩]⟩, ⟨215, [⟨0,384⟩, ⟨384,453⟩]⟩,
    ⟨210, [⟨0,432⟩, ⟨432,455⟩]⟩, ⟨206, [⟨0,432⟩, ⟨432,458⟩]⟩,
    ⟨202, [⟨0,432⟩, ⟨432,461⟩]⟩, ⟨197, [⟨0,432⟩, ⟨432,464⟩]⟩,
    ⟨192, [⟨0,456⟩, ⟨456,466⟩]⟩, ⟨187, [⟨0,469⟩]⟩,
    ⟨182, [⟨0,471⟩]⟩, ⟨177, [⟨0,474⟩]⟩,
    ⟨172, [⟨0,476⟩]⟩, ⟨166, [⟨0,478⟩]⟩,
    ⟨161, [⟨0,480⟩]⟩, ⟨155, [⟨0,482⟩]⟩,
    ⟨150, [⟨0,484⟩]⟩, ⟨144, [⟨0,486⟩]⟩,
    ⟨138, [⟨0,488⟩]⟩, ⟨132, [⟨0,490⟩]⟩,
    ⟨125, [⟨0,492⟩]⟩,
    ⟨119, [⟨0,493⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment025_480 : Segment quarter 25 480 512 16617 :=
  Segment.checked 480 512 16617 [
    ⟨113, [⟨0,495⟩]⟩, ⟨106, [⟨0,496⟩]⟩,
    ⟨100, [⟨0,498⟩]⟩, ⟨93, [⟨0,499⟩]⟩,
    ⟨86, [⟨0,500⟩]⟩, ⟨79, [⟨0,501⟩]⟩,
    ⟨72, [⟨10,502⟩]⟩, ⟨65, [⟨19,503⟩]⟩,
    ⟨58, [⟨23,504⟩]⟩, ⟨50, [⟨26,505⟩]⟩,
    ⟨42, [⟨27,506⟩]⟩, ⟨34, [⟨28,507⟩]⟩,
    ⟨25, [⟨29,507⟩]⟩, ⟨14, [⟨30,508⟩]⟩,
    ⟨0, [⟨31,508⟩]⟩, ⟨0, [⟨32,509⟩]⟩,
    ⟨0, [⟨34,509⟩]⟩, ⟨0, [⟨36,509⟩]⟩,
    ⟨0, [⟨38,509⟩]⟩, ⟨0, [⟨41,509⟩]⟩,
    ⟨0, [⟨44,509⟩]⟩, ⟨0, [⟨47,509⟩]⟩,
    ⟨0, [⟨51,509⟩]⟩, ⟨18, [⟨54,508⟩]⟩,
    ⟨28, [⟨57,508⟩]⟩, ⟨37, [⟨60,507⟩]⟩,
    ⟨45, [⟨63,507⟩]⟩, ⟨53, [⟨0,9⟩, ⟨66,506⟩]⟩,
    ⟨60, [⟨0,24⟩, ⟨67,505⟩]⟩, ⟨67, [⟨0,34⟩, ⟨68,505⟩]⟩,
    ⟨75, [⟨0,43⟩, ⟨68,504⟩]⟩,
    ⟨82, [⟨0,55⟩, ⟨65,96⟩, ⟨96,503⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row025 : Segment quarter 25 0 512 147231 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment025_000 segment025_032) (Segment.join segment025_064 segment025_096)) (Segment.join (Segment.join segment025_128 segment025_160) (Segment.join segment025_192 segment025_224))) (Segment.join (Segment.join (Segment.join segment025_256 segment025_288) (Segment.join segment025_320 segment025_352)) (Segment.join (Segment.join segment025_384 segment025_416) (Segment.join segment025_448 segment025_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_000 : Segment quarter 26 0 32 20943 :=
  Segment.checked 0 32 20943 [
    ⟨92, [⟨0,72⟩, ⟨72,192⟩, ⟨192,501⟩]⟩, ⟨99, [⟨0,72⟩, ⟨72,96⟩, ⟨96,500⟩]⟩,
    ⟨106, [⟨0,48⟩, ⟨48,96⟩, ⟨96,499⟩]⟩, ⟨112, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨125, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨138, [⟨0,96⟩, ⟨96,491⟩]⟩,
    ⟨144, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩, ⟨150, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩,
    ⟨156, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩, ⟨162, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩,
    ⟨168, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩, ⟨174, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩,
    ⟨179, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩, ⟨185, [⟨0,192⟩, ⟨192,476⟩]⟩,
    ⟨190, [⟨0,192⟩, ⟨192,474⟩]⟩, ⟨196, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨201, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,432⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_032 : Segment quarter 26 32 64 20458 :=
  Segment.checked 32 64 20458 [
    ⟨257, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,415⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,404⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,400⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,380⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨276, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨275, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨273, [⟨0,331⟩]⟩, ⟨271, [⟨0,326⟩]⟩,
    ⟨269, [⟨0,321⟩]⟩, ⟨267, [⟨0,316⟩]⟩,
    ⟨264, [⟨0,311⟩]⟩, ⟨261, [⟨0,306⟩]⟩,
    ⟨258, [⟨0,300⟩]⟩,
    ⟨255, [⟨0,295⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_064 : Segment quarter 26 64 96 9954 :=
  Segment.checked 64 96 9954 [
    ⟨252, [⟨0,290⟩]⟩, ⟨248, [⟨0,284⟩]⟩,
    ⟨244, [⟨0,278⟩]⟩, ⟨240, [⟨0,272⟩]⟩,
    ⟨236, [⟨0,267⟩]⟩, ⟨231, [⟨0,261⟩]⟩,
    ⟨226, [⟨0,254⟩]⟩, ⟨221, [⟨0,248⟩]⟩,
    ⟨216, [⟨0,242⟩]⟩, ⟨211, [⟨0,235⟩]⟩,
    ⟨205, [⟨0,228⟩]⟩, ⟨199, [⟨0,221⟩]⟩,
    ⟨192, [⟨0,214⟩]⟩, ⟨186, [⟨0,207⟩]⟩,
    ⟨179, [⟨0,199⟩]⟩, ⟨171, [⟨0,191⟩]⟩,
    ⟨164, [⟨0,182⟩]⟩, ⟨156, [⟨0,173⟩]⟩,
    ⟨147, [⟨0,164⟩]⟩, ⟨138, [⟨0,154⟩]⟩,
    ⟨128, [⟨0,144⟩]⟩, ⟨118, [⟨0,132⟩]⟩,
    ⟨107, [⟨0,120⟩]⟩, ⟨94, [⟨0,106⟩]⟩,
    ⟨79, [⟨0,90⟩]⟩, ⟨62, [⟨0,70⟩]⟩,
    ⟨37, [⟨0,41⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_096 : Segment quarter 26 96 128 4482 :=
  Segment.checked 96 128 4482 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨214,263⟩]⟩,
    ⟨0, [⟨202,273⟩]⟩, ⟨0, [⟨192,280⟩]⟩,
    ⟨0, [⟨183,286⟩]⟩, ⟨0, [⟨175,291⟩]⟩,
    ⟨0, [⟨168,296⟩]⟩, ⟨0, [⟨161,300⟩]⟩,
    ⟨0, [⟨155,303⟩]⟩, ⟨0, [⟨149,306⟩]⟩,
    ⟨0, [⟨143,309⟩]⟩, ⟨0, [⟨137,312⟩]⟩,
    ⟨0, [⟨132,314⟩]⟩, ⟨0, [⟨126,317⟩]⟩,
    ⟨0, [⟨121,319⟩]⟩, ⟨0, [⟨116,320⟩]⟩,
    ⟨0, [⟨111,322⟩]⟩, ⟨0, [⟨106,324⟩]⟩,
    ⟨0, [⟨101,325⟩]⟩, ⟨0, [⟨97,326⟩]⟩,
    ⟨0, [⟨92,327⟩]⟩, ⟨0, [⟨88,328⟩]⟩,
    ⟨0, [⟨83,329⟩]⟩, ⟨0, [⟨79,329⟩]⟩,
    ⟨0, [⟨75,330⟩]⟩,
    ⟨0, [⟨71,330⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_128 : Segment quarter 26 128 160 9643 :=
  Segment.checked 128 160 9643 [
    ⟨0, [⟨67,331⟩]⟩, ⟨0, [⟨63,331⟩]⟩,
    ⟨0, [⟨59,331⟩]⟩, ⟨0, [⟨55,331⟩]⟩,
    ⟨0, [⟨52,330⟩]⟩, ⟨0, [⟨48,330⟩]⟩,
    ⟨0, [⟨45,329⟩]⟩, ⟨0, [⟨42,329⟩]⟩,
    ⟨0, [⟨38,328⟩]⟩, ⟨0, [⟨35,327⟩]⟩,
    ⟨0, [⟨32,326⟩]⟩, ⟨0, [⟨29,325⟩]⟩,
    ⟨0, [⟨27,324⟩]⟩, ⟨0, [⟨24,323⟩]⟩,
    ⟨0, [⟨21,321⟩]⟩, ⟨0, [⟨19,320⟩]⟩,
    ⟨0, [⟨17,318⟩]⟩, ⟨0, [⟨15,317⟩]⟩,
    ⟨0, [⟨13,315⟩]⟩, ⟨0, [⟨12,313⟩]⟩,
    ⟨0, [⟨10,311⟩]⟩, ⟨0, [⟨9,309⟩]⟩,
    ⟨0, [⟨9,307⟩]⟩, ⟨0, [⟨8,304⟩]⟩,
    ⟨0, [⟨8,302⟩]⟩, ⟨0, [⟨8,299⟩]⟩,
    ⟨31, [⟨8,296⟩]⟩, ⟨49, [⟨8,294⟩]⟩,
    ⟨62, [⟨8,291⟩]⟩, ⟨73, [⟨7,288⟩]⟩,
    ⟨81, [⟨6,284⟩]⟩,
    ⟨89, [⟨5,281⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_160 : Segment quarter 26 160 192 10043 :=
  Segment.checked 160 192 10043 [
    ⟨96, [⟨0,278⟩]⟩, ⟨102, [⟨0,274⟩]⟩,
    ⟨107, [⟨0,270⟩]⟩, ⟨112, [⟨0,267⟩]⟩,
    ⟨116, [⟨0,263⟩]⟩, ⟨120, [⟨0,259⟩]⟩,
    ⟨124, [⟨0,255⟩]⟩, ⟨127, [⟨0,250⟩]⟩,
    ⟨129, [⟨0,246⟩]⟩, ⟨132, [⟨0,241⟩]⟩,
    ⟨133, [⟨0,236⟩]⟩, ⟨135, [⟨0,232⟩]⟩,
    ⟨136, [⟨0,227⟩]⟩, ⟨137, [⟨0,221⟩]⟩,
    ⟨137, [⟨0,216⟩]⟩, ⟨137, [⟨0,210⟩]⟩,
    ⟨136, [⟨0,204⟩]⟩, ⟨135, [⟨0,198⟩]⟩,
    ⟨134, [⟨0,192⟩]⟩, ⟨132, [⟨0,186⟩]⟩,
    ⟨129, [⟨0,179⟩]⟩, ⟨127, [⟨0,172⟩]⟩,
    ⟨123, [⟨0,165⟩]⟩, ⟨119, [⟨0,157⟩]⟩,
    ⟨115, [⟨0,149⟩]⟩, ⟨110, [⟨0,140⟩]⟩,
    ⟨104, [⟨0,131⟩]⟩, ⟨98, [⟨0,121⟩]⟩,
    ⟨90, [⟨0,110⟩]⟩, ⟨82, [⟨0,98⟩]⟩,
    ⟨71, [⟨0,84⟩]⟩,
    ⟨59, [⟨0,68⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_192 : Segment quarter 26 192 224 88 :=
  Segment.checked 192 224 88 [
    ⟨42, [⟨0,46⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment026_224 : Segment quarter 26 224 256 0 :=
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
theorem segment026_256 : Segment quarter 26 256 288 0 :=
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
theorem segment026_288 : Segment quarter 26 288 320 4594 :=
  Segment.checked 288 320 4594 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨14, []⟩,
    ⟨38, [⟨0,38⟩]⟩, ⟨50, [⟨0,57⟩]⟩,
    ⟨60, [⟨0,71⟩]⟩, ⟨67, [⟨0,82⟩]⟩,
    ⟨73, [⟨0,93⟩]⟩, ⟨78, [⟨0,102⟩]⟩,
    ⟨82, [⟨0,110⟩]⟩, ⟨86, [⟨0,118⟩]⟩,
    ⟨88, [⟨0,125⟩]⟩, ⟨90, [⟨0,132⟩]⟩,
    ⟨91, [⟨0,138⟩]⟩, ⟨92, [⟨0,144⟩]⟩,
    ⟨92, [⟨0,150⟩]⟩, ⟨91, [⟨0,155⟩]⟩,
    ⟨89, [⟨0,160⟩]⟩, ⟨87, [⟨0,165⟩]⟩,
    ⟨84, [⟨0,170⟩]⟩, ⟨81, [⟨0,174⟩]⟩,
    ⟨77, [⟨7,179⟩]⟩, ⟨72, [⟨9,183⟩]⟩,
    ⟨66, [⟨10,187⟩]⟩,
    ⟨59, [⟨10,190⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_320 : Segment quarter 26 320 352 5899 :=
  Segment.checked 320 352 5899 [
    ⟨50, [⟨10,194⟩]⟩, ⟨38, [⟨10,197⟩]⟩,
    ⟨18, [⟨10,201⟩]⟩, ⟨0, [⟨10,204⟩]⟩,
    ⟨0, [⟨10,207⟩]⟩, ⟨0, [⟨10,209⟩]⟩,
    ⟨0, [⟨11,212⟩]⟩, ⟨0, [⟨12,214⟩]⟩,
    ⟨0, [⟨13,217⟩]⟩, ⟨0, [⟨14,219⟩]⟩,
    ⟨0, [⟨16,221⟩]⟩, ⟨0, [⟨18,223⟩]⟩,
    ⟨0, [⟨21,224⟩]⟩, ⟨0, [⟨23,226⟩]⟩,
    ⟨0, [⟨26,227⟩]⟩, ⟨0, [⟨29,228⟩]⟩,
    ⟨0, [⟨32,229⟩]⟩, ⟨0, [⟨36,230⟩]⟩,
    ⟨0, [⟨39,231⟩]⟩, ⟨0, [⟨43,231⟩]⟩,
    ⟨0, [⟨47,232⟩]⟩, ⟨0, [⟨51,232⟩]⟩,
    ⟨0, [⟨56,232⟩]⟩, ⟨0, [⟨60,231⟩]⟩,
    ⟨0, [⟨65,231⟩]⟩, ⟨0, [⟨70,230⟩]⟩,
    ⟨0, [⟨75,229⟩]⟩, ⟨0, [⟨81,227⟩]⟩,
    ⟨0, [⟨87,226⟩]⟩, ⟨0, [⟨93,224⟩]⟩,
    ⟨0, [⟨99,221⟩]⟩,
    ⟨0, [⟨107,218⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_352 : Segment quarter 26 352 384 304 :=
  Segment.checked 352 384 304 [
    ⟨0, [⟨114,214⟩]⟩, ⟨0, [⟨123,209⟩]⟩,
    ⟨0, [⟨133,203⟩]⟩, ⟨0, [⟨146,194⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment026_384 : Segment quarter 26 384 416 4804 :=
  Segment.checked 384 416 4804 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨68, [⟨0,78⟩]⟩,
    ⟨85, [⟨0,98⟩]⟩, ⟨100, [⟨0,114⟩]⟩,
    ⟨112, [⟨0,128⟩]⟩, ⟨124, [⟨0,141⟩]⟩,
    ⟨134, [⟨0,153⟩]⟩, ⟨143, [⟨0,164⟩]⟩,
    ⟨152, [⟨0,174⟩]⟩, ⟨160, [⟨0,184⟩]⟩,
    ⟨168, [⟨0,193⟩]⟩, ⟨175, [⟨0,202⟩]⟩,
    ⟨182, [⟨0,211⟩]⟩, ⟨189, [⟨0,219⟩]⟩,
    ⟨195, [⟨0,227⟩]⟩,
    ⟨201, [⟨0,234⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_416 : Segment quarter 26 416 448 18569 :=
  Segment.checked 416 448 18569 [
    ⟨206, [⟨0,242⟩]⟩, ⟨211, [⟨0,249⟩]⟩,
    ⟨216, [⟨0,256⟩]⟩, ⟨221, [⟨0,263⟩]⟩,
    ⟨225, [⟨0,269⟩]⟩, ⟨229, [⟨0,276⟩]⟩,
    ⟨233, [⟨0,282⟩]⟩, ⟨237, [⟨0,288⟩]⟩,
    ⟨240, [⟨0,294⟩]⟩, ⟨244, [⟨0,300⟩]⟩,
    ⟨246, [⟨0,306⟩]⟩, ⟨249, [⟨0,311⟩]⟩,
    ⟨252, [⟨0,317⟩]⟩, ⟨254, [⟨0,323⟩]⟩,
    ⟨256, [⟨0,328⟩]⟩, ⟨258, [⟨0,333⟩]⟩,
    ⟨259, [⟨0,338⟩]⟩, ⟨261, [⟨0,343⟩]⟩,
    ⟨262, [⟨0,348⟩]⟩, ⟨263, [⟨0,353⟩]⟩,
    ⟨263, [⟨0,358⟩]⟩, ⟨264, [⟨0,363⟩]⟩,
    ⟨264, [⟨0,368⟩]⟩, ⟨264, [⟨0,372⟩]⟩,
    ⟨263, [⟨0,377⟩]⟩, ⟨263, [⟨0,381⟩]⟩,
    ⟨262, [⟨0,385⟩]⟩, ⟨261, [⟨0,390⟩]⟩,
    ⟨260, [⟨0,394⟩]⟩, ⟨258, [⟨0,398⟩]⟩,
    ⟨257, [⟨0,402⟩]⟩,
    ⟨255, [⟨0,406⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_448 : Segment quarter 26 448 480 20891 :=
  Segment.checked 448 480 20891 [
    ⟨253, [⟨0,410⟩]⟩, ⟨251, [⟨0,414⟩]⟩,
    ⟨249, [⟨0,417⟩]⟩, ⟨246, [⟨0,421⟩]⟩,
    ⟨244, [⟨0,425⟩]⟩, ⟨241, [⟨0,428⟩]⟩,
    ⟨238, [⟨0,432⟩]⟩, ⟨235, [⟨0,435⟩]⟩,
    ⟨231, [⟨0,432⟩, ⟨432,438⟩]⟩, ⟨228, [⟨0,432⟩, ⟨432,442⟩]⟩,
    ⟨224, [⟨0,432⟩, ⟨432,445⟩]⟩, ⟨220, [⟨0,432⟩, ⟨432,448⟩]⟩,
    ⟨216, [⟨0,432⟩, ⟨432,451⟩]⟩, ⟨212, [⟨0,444⟩, ⟨444,454⟩]⟩,
    ⟨208, [⟨0,432⟩, ⟨432,457⟩]⟩, ⟨204, [⟨0,459⟩]⟩,
    ⟨199, [⟨0,462⟩]⟩, ⟨194, [⟨0,465⟩]⟩,
    ⟨189, [⟨0,467⟩]⟩, ⟨184, [⟨0,470⟩]⟩,
    ⟨179, [⟨0,472⟩]⟩, ⟨174, [⟨0,475⟩]⟩,
    ⟨169, [⟨0,477⟩]⟩, ⟨163, [⟨0,479⟩]⟩,
    ⟨158, [⟨0,481⟩]⟩, ⟨152, [⟨0,483⟩]⟩,
    ⟨146, [⟨0,485⟩]⟩, ⟨140, [⟨0,487⟩]⟩,
    ⟨134, [⟨0,489⟩]⟩, ⟨128, [⟨0,491⟩]⟩,
    ⟨122, [⟨0,492⟩]⟩,
    ⟨115, [⟨0,494⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment026_480 : Segment quarter 26 480 512 16595 :=
  Segment.checked 480 512 16595 [
    ⟨109, [⟨0,495⟩]⟩, ⟨102, [⟨0,497⟩]⟩,
    ⟨96, [⟨0,498⟩]⟩, ⟨89, [⟨0,499⟩]⟩,
    ⟨82, [⟨0,501⟩]⟩, ⟨75, [⟨0,502⟩]⟩,
    ⟨68, [⟨16,503⟩]⟩, ⟨61, [⟨21,504⟩]⟩,
    ⟨53, [⟨24,505⟩]⟩, ⟨46, [⟨26,505⟩]⟩,
    ⟨38, [⟨27,506⟩]⟩, ⟨29, [⟨28,507⟩]⟩,
    ⟨19, [⟨29,507⟩]⟩, ⟨0, [⟨30,508⟩]⟩,
    ⟨0, [⟨31,508⟩]⟩, ⟨0, [⟨33,509⟩]⟩,
    ⟨0, [⟨34,509⟩]⟩, ⟨0, [⟨37,509⟩]⟩,
    ⟨0, [⟨39,509⟩]⟩, ⟨0, [⟨42,509⟩]⟩,
    ⟨0, [⟨46,509⟩]⟩, ⟨0, [⟨49,509⟩]⟩,
    ⟨10, [⟨52,508⟩]⟩, ⟨23, [⟨56,508⟩]⟩,
    ⟨32, [⟨59,507⟩]⟩, ⟨41, [⟨62,507⟩]⟩,
    ⟨48, [⟨65,506⟩]⟩, ⟨56, [⟨0,18⟩, ⟨67,506⟩]⟩,
    ⟨64, [⟨0,29⟩, ⟨69,505⟩]⟩, ⟨71, [⟨0,39⟩, ⟨69,504⟩]⟩,
    ⟨78, [⟨0,49⟩, ⟨68,503⟩]⟩,
    ⟨85, [⟨0,60⟩, ⟨60,72⟩, ⟨72,502⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row026 : Segment quarter 26 0 512 147267 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment026_000 segment026_032) (Segment.join segment026_064 segment026_096)) (Segment.join (Segment.join segment026_128 segment026_160) (Segment.join segment026_192 segment026_224))) (Segment.join (Segment.join (Segment.join segment026_256 segment026_288) (Segment.join segment026_320 segment026_352)) (Segment.join (Segment.join segment026_384 segment026_416) (Segment.join segment026_448 segment026_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_000 : Segment quarter 27 0 32 20991 :=
  Segment.checked 0 32 20991 [
    ⟨95, [⟨0,72⟩, ⟨72,96⟩, ⟨96,500⟩]⟩, ⟨102, [⟨0,48⟩, ⟨48,96⟩, ⟨96,499⟩]⟩,
    ⟨109, [⟨0,96⟩, ⟨96,498⟩]⟩, ⟨116, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨129, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,492⟩]⟩, ⟨141, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩, ⟨165, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩,
    ⟨171, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩, ⟨177, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩,
    ⟨182, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩, ⟨188, [⟨0,192⟩, ⟨192,475⟩]⟩,
    ⟨193, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,431⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_032 : Segment quarter 27 32 64 20393 :=
  Segment.checked 32 64 20393 [
    ⟨259, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,413⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,402⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,398⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,394⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,348⟩]⟩, ⟨277, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨276, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨274, [⟨0,330⟩, ⟨330,333⟩]⟩,
    ⟨272, [⟨0,329⟩]⟩, ⟨270, [⟨0,324⟩]⟩,
    ⟨268, [⟨0,319⟩]⟩, ⟨266, [⟨0,314⟩]⟩,
    ⟨263, [⟨0,308⟩]⟩, ⟨260, [⟨0,303⟩]⟩,
    ⟨257, [⟨0,298⟩]⟩,
    ⟨254, [⟨0,292⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_064 : Segment quarter 27 64 96 9728 :=
  Segment.checked 64 96 9728 [
    ⟨250, [⟨0,287⟩]⟩, ⟨246, [⟨0,281⟩]⟩,
    ⟨242, [⟨0,276⟩]⟩, ⟨238, [⟨0,270⟩]⟩,
    ⟨234, [⟨0,264⟩]⟩, ⟨229, [⟨0,258⟩]⟩,
    ⟨224, [⟨0,252⟩]⟩, ⟨219, [⟨0,245⟩]⟩,
    ⟨214, [⟨0,239⟩]⟩, ⟨208, [⟨0,232⟩]⟩,
    ⟨202, [⟨0,225⟩]⟩, ⟨196, [⟨0,218⟩]⟩,
    ⟨190, [⟨0,211⟩]⟩, ⟨183, [⟨0,203⟩]⟩,
    ⟨176, [⟨0,195⟩]⟩, ⟨168, [⟨0,187⟩]⟩,
    ⟨161, [⟨0,179⟩]⟩, ⟨152, [⟨0,170⟩]⟩,
    ⟨144, [⟨0,160⟩]⟩, ⟨134, [⟨0,150⟩]⟩,
    ⟨124, [⟨0,139⟩]⟩, ⟨113, [⟨0,127⟩]⟩,
    ⟨102, [⟨0,114⟩]⟩, ⟨88, [⟨0,99⟩]⟩,
    ⟨73, [⟨0,82⟩]⟩, ⟨53, [⟨0,60⟩]⟩,
    ⟨21, [⟨0,21⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_096 : Segment quarter 27 96 128 4745 :=
  Segment.checked 96 128 4745 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨216,264⟩]⟩, ⟨0, [⟨203,274⟩]⟩,
    ⟨0, [⟨193,281⟩]⟩, ⟨0, [⟨184,287⟩]⟩,
    ⟨0, [⟨177,292⟩]⟩, ⟨0, [⟨169,297⟩]⟩,
    ⟨0, [⟨163,301⟩]⟩, ⟨0, [⟨156,304⟩]⟩,
    ⟨0, [⟨150,307⟩]⟩, ⟨0, [⟨144,310⟩]⟩,
    ⟨0, [⟨139,313⟩]⟩, ⟨0, [⟨133,316⟩]⟩,
    ⟨0, [⟨128,318⟩]⟩, ⟨0, [⟨122,320⟩]⟩,
    ⟨0, [⟨117,322⟩]⟩, ⟨0, [⟨112,323⟩]⟩,
    ⟨0, [⟨107,325⟩]⟩, ⟨0, [⟨103,326⟩]⟩,
    ⟨0, [⟨98,327⟩]⟩, ⟨0, [⟨93,329⟩]⟩,
    ⟨0, [⟨89,329⟩]⟩, ⟨0, [⟨85,330⟩]⟩,
    ⟨0, [⟨80,331⟩]⟩, ⟨0, [⟨76,332⟩]⟩,
    ⟨0, [⟨72,332⟩]⟩,
    ⟨0, [⟨68,332⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_128 : Segment quarter 27 128 160 9773 :=
  Segment.checked 128 160 9773 [
    ⟨0, [⟨64,332⟩]⟩, ⟨0, [⟨60,333⟩]⟩,
    ⟨0, [⟨57,332⟩]⟩, ⟨0, [⟨53,332⟩]⟩,
    ⟨0, [⟨49,332⟩]⟩, ⟨0, [⟨46,331⟩]⟩,
    ⟨0, [⟨43,331⟩]⟩, ⟨0, [⟨39,330⟩]⟩,
    ⟨0, [⟨36,329⟩]⟩, ⟨0, [⟨33,328⟩]⟩,
    ⟨0, [⟨30,327⟩]⟩, ⟨0, [⟨27,326⟩]⟩,
    ⟨0, [⟨25,325⟩]⟩, ⟨0, [⟨22,324⟩]⟩,
    ⟨0, [⟨20,322⟩]⟩, ⟨0, [⟨18,321⟩]⟩,
    ⟨0, [⟨15,319⟩]⟩, ⟨0, [⟨14,317⟩]⟩,
    ⟨0, [⟨12,315⟩]⟩, ⟨0, [⟨11,313⟩]⟩,
    ⟨0, [⟨10,311⟩]⟩, ⟨0, [⟨9,309⟩]⟩,
    ⟨0, [⟨8,307⟩]⟩, ⟨0, [⟨8,304⟩]⟩,
    ⟨0, [⟨8,302⟩]⟩, ⟨21, [⟨8,299⟩]⟩,
    ⟨44, [⟨8,296⟩]⟩, ⟨58, [⟨8,293⟩]⟩,
    ⟨69, [⟨8,290⟩]⟩, ⟨79, [⟨7,287⟩]⟩,
    ⟨87, [⟨5,284⟩]⟩,
    ⟨94, [⟨0,281⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_160 : Segment quarter 27 160 192 9978 :=
  Segment.checked 160 192 9978 [
    ⟨100, [⟨0,277⟩]⟩, ⟨106, [⟨0,274⟩]⟩,
    ⟨111, [⟨0,270⟩]⟩, ⟨115, [⟨0,266⟩]⟩,
    ⟨119, [⟨0,262⟩]⟩, ⟨123, [⟨0,258⟩]⟩,
    ⟨126, [⟨0,254⟩]⟩, ⟨129, [⟨0,249⟩]⟩,
    ⟨131, [⟨0,245⟩]⟩, ⟨133, [⟨0,240⟩]⟩,
    ⟨135, [⟨0,235⟩]⟩, ⟨136, [⟨0,230⟩]⟩,
    ⟨137, [⟨0,225⟩]⟩, ⟨138, [⟨0,220⟩]⟩,
    ⟨138, [⟨0,214⟩]⟩, ⟨138, [⟨0,209⟩]⟩,
    ⟨137, [⟨0,203⟩]⟩, ⟨135, [⟨0,197⟩]⟩,
    ⟨134, [⟨0,190⟩]⟩, ⟨131, [⟨0,184⟩]⟩,
    ⟨129, [⟨0,177⟩]⟩, ⟨126, [⟨0,169⟩]⟩,
    ⟨122, [⟨0,162⟩]⟩, ⟨118, [⟨0,154⟩]⟩,
    ⟨113, [⟨0,146⟩]⟩, ⟨108, [⟨0,137⟩]⟩,
    ⟨102, [⟨0,127⟩]⟩, ⟨95, [⟨0,117⟩]⟩,
    ⟨87, [⟨0,106⟩]⟩, ⟨78, [⟨0,93⟩]⟩,
    ⟨67, [⟨0,78⟩]⟩,
    ⟨53, [⟨0,60⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_192 : Segment quarter 27 192 224 66 :=
  Segment.checked 192 224 66 [
    ⟨32, [⟨0,34⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment027_224 : Segment quarter 27 224 256 0 :=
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
theorem segment027_256 : Segment quarter 27 256 288 0 :=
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
theorem segment027_288 : Segment quarter 27 288 320 4646 :=
  Segment.checked 288 320 4646 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨26, [⟨0,17⟩]⟩,
    ⟨43, [⟨0,46⟩]⟩, ⟨54, [⟨0,62⟩]⟩,
    ⟨63, [⟨0,75⟩]⟩, ⟨69, [⟨0,86⟩]⟩,
    ⟨75, [⟨0,96⟩]⟩, ⟨79, [⟨0,105⟩]⟩,
    ⟨83, [⟨0,113⟩]⟩, ⟨86, [⟨0,120⟩]⟩,
    ⟨88, [⟨0,127⟩]⟩, ⟨90, [⟨0,133⟩]⟩,
    ⟨91, [⟨0,140⟩]⟩, ⟨91, [⟨0,145⟩]⟩,
    ⟨90, [⟨0,151⟩]⟩, ⟨89, [⟨0,156⟩]⟩,
    ⟨87, [⟨0,161⟩]⟩, ⟨85, [⟨0,166⟩]⟩,
    ⟨82, [⟨0,171⟩]⟩, ⟨78, [⟨6,175⟩]⟩,
    ⟨73, [⟨8,179⟩]⟩, ⟨68, [⟨9,183⟩]⟩,
    ⟨61, [⟨10,187⟩]⟩,
    ⟨53, [⟨10,191⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_320 : Segment quarter 27 320 352 5727 :=
  Segment.checked 320 352 5727 [
    ⟨42, [⟨11,194⟩]⟩, ⟨27, [⟨11,198⟩]⟩,
    ⟨0, [⟨11,201⟩]⟩, ⟨0, [⟨10,204⟩]⟩,
    ⟨0, [⟨10,207⟩]⟩, ⟨0, [⟨11,209⟩]⟩,
    ⟨0, [⟨11,212⟩]⟩, ⟨0, [⟨12,214⟩]⟩,
    ⟨0, [⟨14,216⟩]⟩, ⟨0, [⟨16,218⟩]⟩,
    ⟨0, [⟨18,220⟩]⟩, ⟨0, [⟨20,222⟩]⟩,
    ⟨0, [⟨22,223⟩]⟩, ⟨0, [⟨25,225⟩]⟩,
    ⟨0, [⟨28,226⟩]⟩, ⟨0, [⟨31,227⟩]⟩,
    ⟨0, [⟨35,228⟩]⟩, ⟨0, [⟨38,229⟩]⟩,
    ⟨0, [⟨42,229⟩]⟩, ⟨0, [⟨46,230⟩]⟩,
    ⟨0, [⟨50,230⟩]⟩, ⟨0, [⟨55,230⟩]⟩,
    ⟨0, [⟨59,229⟩]⟩, ⟨0, [⟨64,229⟩]⟩,
    ⟨0, [⟨69,228⟩]⟩, ⟨0, [⟨74,227⟩]⟩,
    ⟨0, [⟨80,226⟩]⟩, ⟨0, [⟨85,224⟩]⟩,
    ⟨0, [⟨92,222⟩]⟩, ⟨0, [⟨98,219⟩]⟩,
    ⟨0, [⟨105,216⟩]⟩,
    ⟨0, [⟨113,212⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_352 : Segment quarter 27 352 384 205 :=
  Segment.checked 352 384 205 [
    ⟨0, [⟨122,208⟩]⟩, ⟨0, [⟨132,202⟩]⟩,
    ⟨0, [⟨144,193⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment027_384 : Segment quarter 27 384 416 4998 :=
  Segment.checked 384 416 4998 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,63⟩]⟩, ⟨76, [⟨0,86⟩]⟩,
    ⟨91, [⟨0,105⟩]⟩, ⟨105, [⟨0,120⟩]⟩,
    ⟨117, [⟨0,134⟩]⟩, ⟨128, [⟨0,146⟩]⟩,
    ⟨138, [⟨0,158⟩]⟩, ⟨147, [⟨0,168⟩]⟩,
    ⟨155, [⟨0,178⟩]⟩, ⟨163, [⟨0,188⟩]⟩,
    ⟨171, [⟨0,197⟩]⟩, ⟨178, [⟨0,206⟩]⟩,
    ⟨185, [⟨0,214⟩]⟩, ⟨191, [⟨0,222⟩]⟩,
    ⟨197, [⟨0,230⟩]⟩,
    ⟨203, [⟨0,237⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_416 : Segment quarter 27 416 448 18655 :=
  Segment.checked 416 448 18655 [
    ⟨208, [⟨0,245⟩]⟩, ⟨213, [⟨0,252⟩]⟩,
    ⟨218, [⟨0,259⟩]⟩, ⟨223, [⟨0,265⟩]⟩,
    ⟨227, [⟨0,272⟩]⟩, ⟨231, [⟨0,278⟩]⟩,
    ⟨235, [⟨0,285⟩]⟩, ⟨238, [⟨0,291⟩]⟩,
    ⟨242, [⟨0,297⟩]⟩, ⟨245, [⟨0,303⟩]⟩,
    ⟨247, [⟨0,308⟩]⟩, ⟨250, [⟨0,314⟩]⟩,
    ⟨252, [⟨0,319⟩]⟩, ⟨254, [⟨0,325⟩]⟩,
    ⟨256, [⟨0,330⟩]⟩, ⟨258, [⟨0,335⟩]⟩,
    ⟨259, [⟨0,341⟩]⟩, ⟨261, [⟨0,346⟩]⟩,
    ⟨262, [⟨0,351⟩]⟩, ⟨263, [⟨0,355⟩]⟩,
    ⟨263, [⟨0,360⟩]⟩, ⟨263, [⟨0,365⟩]⟩,
    ⟨263, [⟨0,370⟩]⟩, ⟨263, [⟨0,374⟩]⟩,
    ⟨263, [⟨0,379⟩]⟩, ⟨262, [⟨0,383⟩]⟩,
    ⟨261, [⟨0,387⟩]⟩, ⟨260, [⟨0,392⟩]⟩,
    ⟨259, [⟨0,396⟩]⟩, ⟨257, [⟨0,400⟩]⟩,
    ⟨256, [⟨0,404⟩]⟩,
    ⟨254, [⟨0,408⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_448 : Segment quarter 27 448 480 20849 :=
  Segment.checked 448 480 20849 [
    ⟨252, [⟨0,412⟩]⟩, ⟨249, [⟨0,415⟩]⟩,
    ⟨247, [⟨0,419⟩]⟩, ⟨245, [⟨0,423⟩]⟩,
    ⟨242, [⟨0,426⟩]⟩, ⟨239, [⟨0,430⟩]⟩,
    ⟨236, [⟨0,433⟩]⟩, ⟨233, [⟨0,437⟩]⟩,
    ⟨229, [⟨0,440⟩]⟩, ⟨226, [⟨0,443⟩]⟩,
    ⟨222, [⟨0,446⟩]⟩, ⟨218, [⟨0,449⟩]⟩,
    ⟨214, [⟨0,452⟩]⟩, ⟨210, [⟨0,455⟩]⟩,
    ⟨205, [⟨0,458⟩]⟩, ⟨201, [⟨0,461⟩]⟩,
    ⟨196, [⟨0,463⟩]⟩, ⟨192, [⟨0,466⟩]⟩,
    ⟨187, [⟨0,468⟩]⟩, ⟨182, [⟨0,471⟩]⟩,
    ⟨176, [⟨0,473⟩]⟩, ⟨171, [⟨0,476⟩]⟩,
    ⟨166, [⟨0,478⟩]⟩, ⟨160, [⟨0,480⟩]⟩,
    ⟨154, [⟨0,482⟩]⟩, ⟨149, [⟨0,484⟩]⟩,
    ⟨143, [⟨0,486⟩]⟩, ⟨137, [⟨0,488⟩]⟩,
    ⟨131, [⟨0,490⟩]⟩, ⟨125, [⟨0,491⟩]⟩,
    ⟨118, [⟨0,493⟩]⟩,
    ⟨112, [⟨0,494⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment027_480 : Segment quarter 27 480 512 16559 :=
  Segment.checked 480 512 16559 [
    ⟨105, [⟨0,496⟩]⟩, ⟨99, [⟨0,497⟩]⟩,
    ⟨92, [⟨0,499⟩]⟩, ⟨85, [⟨0,500⟩]⟩,
    ⟨78, [⟨0,501⟩]⟩, ⟨71, [⟨13,502⟩]⟩,
    ⟨64, [⟨19,503⟩]⟩, ⟨56, [⟨23,504⟩]⟩,
    ⟨49, [⟨25,505⟩]⟩, ⟨41, [⟨26,506⟩]⟩,
    ⟨32, [⟨27,506⟩]⟩, ⟨23, [⟨28,507⟩]⟩,
    ⟨9, [⟨29,507⟩]⟩, ⟨0, [⟨30,508⟩]⟩,
    ⟨0, [⟨31,508⟩]⟩, ⟨0, [⟨33,509⟩]⟩,
    ⟨0, [⟨35,509⟩]⟩, ⟨0, [⟨38,509⟩]⟩,
    ⟨0, [⟨41,509⟩]⟩, ⟨0, [⟨44,509⟩]⟩,
    ⟨0, [⟨47,509⟩]⟩, ⟨0, [⟨51,508⟩]⟩,
    ⟨16, [⟨54,508⟩]⟩, ⟨27, [⟨58,508⟩]⟩,
    ⟨36, [⟨61,507⟩]⟩, ⟨44, [⟨64,506⟩]⟩,
    ⟨52, [⟨0,11⟩, ⟨67,506⟩]⟩, ⟨60, [⟨0,25⟩, ⟨69,505⟩]⟩,
    ⟨67, [⟨0,34⟩, ⟨70,504⟩]⟩, ⟨74, [⟨0,44⟩, ⟨70,503⟩]⟩,
    ⟨82, [⟨0,54⟩, ⟨68,502⟩]⟩,
    ⟨89, [⟨0,48⟩, ⟨48,72⟩, ⟨72,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row027 : Segment quarter 27 0 512 147313 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment027_000 segment027_032) (Segment.join segment027_064 segment027_096)) (Segment.join (Segment.join segment027_128 segment027_160) (Segment.join segment027_192 segment027_224))) (Segment.join (Segment.join (Segment.join segment027_256 segment027_288) (Segment.join segment027_320 segment027_352)) (Segment.join (Segment.join segment027_384 segment027_416) (Segment.join segment027_448 segment027_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_000 : Segment quarter 28 0 32 21037 :=
  Segment.checked 0 32 21037 [
    ⟨99, [⟨0,72⟩, ⟨72,96⟩, ⟨96,500⟩]⟩, ⟨106, [⟨0,48⟩, ⟨48,96⟩, ⟨96,498⟩]⟩,
    ⟨112, [⟨0,96⟩, ⟨96,497⟩]⟩, ⟨119, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨126, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨138, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩, ⟨168, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩,
    ⟨174, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩, ⟨180, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩,
    ⟨185, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩, ⟨191, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨196, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨201, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,429⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_032 : Segment quarter 28 32 64 20326 :=
  Segment.checked 32 64 20326 [
    ⟨260, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,411⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,404⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,400⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,396⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,392⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,388⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,384⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,380⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨277, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨276, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨274, [⟨0,330⟩, ⟨330,331⟩]⟩,
    ⟨272, [⟨0,326⟩]⟩, ⟨270, [⟨0,321⟩]⟩,
    ⟨267, [⟨0,316⟩]⟩, ⟨265, [⟨0,311⟩]⟩,
    ⟨262, [⟨0,306⟩]⟩, ⟨259, [⟨0,301⟩]⟩,
    ⟨256, [⟨0,295⟩]⟩,
    ⟨252, [⟨0,290⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_064 : Segment quarter 28 64 96 9496 :=
  Segment.checked 64 96 9496 [
    ⟨249, [⟨0,284⟩]⟩, ⟨245, [⟨0,279⟩]⟩,
    ⟨241, [⟨0,273⟩]⟩, ⟨237, [⟨0,267⟩]⟩,
    ⟨232, [⟨0,261⟩]⟩, ⟨227, [⟨0,255⟩]⟩,
    ⟨222, [⟨0,249⟩]⟩, ⟨217, [⟨0,242⟩]⟩,
    ⟨212, [⟨0,236⟩]⟩, ⟨206, [⟨0,229⟩]⟩,
    ⟨200, [⟨0,222⟩]⟩, ⟨194, [⟨0,215⟩]⟩,
    ⟨187, [⟨0,207⟩]⟩, ⟨180, [⟨0,200⟩]⟩,
    ⟨173, [⟨0,192⟩]⟩, ⟨165, [⟨0,184⟩]⟩,
    ⟨157, [⟨0,175⟩]⟩, ⟨149, [⟨0,166⟩]⟩,
    ⟨140, [⟨0,156⟩]⟩, ⟨130, [⟨0,146⟩]⟩,
    ⟨120, [⟨0,134⟩]⟩, ⟨109, [⟨0,122⟩]⟩,
    ⟨96, [⟨0,108⟩]⟩, ⟨82, [⟨0,93⟩]⟩,
    ⟨66, [⟨0,74⟩]⟩, ⟨43, [⟨0,48⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_096 : Segment quarter 28 96 128 5014 :=
  Segment.checked 96 128 5014 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨217,265⟩]⟩,
    ⟨0, [⟨204,275⟩]⟩, ⟨0, [⟨194,282⟩]⟩,
    ⟨0, [⟨186,288⟩]⟩, ⟨0, [⟨178,293⟩]⟩,
    ⟨0, [⟨171,298⟩]⟩, ⟨0, [⟨164,302⟩]⟩,
    ⟨0, [⟨158,305⟩]⟩, ⟨0, [⟨151,309⟩]⟩,
    ⟨0, [⟨146,312⟩]⟩, ⟨0, [⟨140,314⟩]⟩,
    ⟨0, [⟨134,317⟩]⟩, ⟨0, [⟨129,319⟩]⟩,
    ⟨0, [⟨124,321⟩]⟩, ⟨0, [⟨119,323⟩]⟩,
    ⟨0, [⟨114,325⟩]⟩, ⟨0, [⟨109,326⟩]⟩,
    ⟨0, [⟨104,328⟩]⟩, ⟨0, [⟨99,329⟩]⟩,
    ⟨0, [⟨95,330⟩]⟩, ⟨0, [⟨90,331⟩]⟩,
    ⟨0, [⟨86,332⟩]⟩, ⟨0, [⟨81,332⟩]⟩,
    ⟨0, [⟨77,333⟩]⟩, ⟨0, [⟨73,334⟩]⟩,
    ⟨0, [⟨69,334⟩]⟩,
    ⟨0, [⟨65,334⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_128 : Segment quarter 28 128 160 9892 :=
  Segment.checked 128 160 9892 [
    ⟨0, [⟨61,334⟩]⟩, ⟨0, [⟨58,334⟩]⟩,
    ⟨0, [⟨54,334⟩]⟩, ⟨0, [⟨50,334⟩]⟩,
    ⟨0, [⟨47,333⟩]⟩, ⟨0, [⟨44,333⟩]⟩,
    ⟨0, [⟨40,332⟩]⟩, ⟨0, [⟨37,331⟩]⟩,
    ⟨0, [⟨34,330⟩]⟩, ⟨0, [⟨31,329⟩]⟩,
    ⟨0, [⟨28,328⟩]⟩, ⟨0, [⟨26,327⟩]⟩,
    ⟨0, [⟨23,326⟩]⟩, ⟨0, [⟨21,324⟩]⟩,
    ⟨0, [⟨18,323⟩]⟩, ⟨0, [⟨16,321⟩]⟩,
    ⟨0, [⟨14,319⟩]⟩, ⟨0, [⟨13,318⟩]⟩,
    ⟨0, [⟨11,316⟩]⟩, ⟨0, [⟨10,314⟩]⟩,
    ⟨0, [⟨9,311⟩]⟩, ⟨0, [⟨8,309⟩]⟩,
    ⟨0, [⟨8,307⟩]⟩, ⟨0, [⟨8,304⟩]⟩,
    ⟨0, [⟨8,302⟩]⟩, ⟨38, [⟨8,299⟩]⟩,
    ⟨54, [⟨8,296⟩]⟩, ⟨66, [⟨8,293⟩]⟩,
    ⟨76, [⟨7,290⟩]⟩, ⟨84, [⟨6,287⟩]⟩,
    ⟨92, [⟨3,283⟩]⟩,
    ⟨98, [⟨0,280⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_160 : Segment quarter 28 160 192 9901 :=
  Segment.checked 160 192 9901 [
    ⟨104, [⟨0,277⟩]⟩, ⟨109, [⟨0,273⟩]⟩,
    ⟨114, [⟨0,269⟩]⟩, ⟨118, [⟨0,265⟩]⟩,
    ⟨122, [⟨0,261⟩]⟩, ⟨126, [⟨0,257⟩]⟩,
    ⟨129, [⟨0,253⟩]⟩, ⟨131, [⟨0,248⟩]⟩,
    ⟨133, [⟨0,243⟩]⟩, ⟨135, [⟨0,239⟩]⟩,
    ⟨137, [⟨0,234⟩]⟩, ⟨138, [⟨0,229⟩]⟩,
    ⟨138, [⟨0,224⟩]⟩, ⟨139, [⟨0,218⟩]⟩,
    ⟨139, [⟨0,213⟩]⟩, ⟨138, [⟨0,207⟩]⟩,
    ⟨137, [⟨0,201⟩]⟩, ⟨135, [⟨0,194⟩]⟩,
    ⟨133, [⟨0,188⟩]⟩, ⟨131, [⟨0,181⟩]⟩,
    ⟨128, [⟨0,174⟩]⟩, ⟨125, [⟨0,167⟩]⟩,
    ⟨121, [⟨0,159⟩]⟩, ⟨117, [⟨0,151⟩]⟩,
    ⟨112, [⟨0,142⟩]⟩, ⟨106, [⟨0,133⟩]⟩,
    ⟨100, [⟨0,123⟩]⟩, ⟨92, [⟨0,113⟩]⟩,
    ⟨84, [⟨0,101⟩]⟩, ⟨74, [⟨0,88⟩]⟩,
    ⟨62, [⟨0,72⟩]⟩,
    ⟨46, [⟨0,51⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_192 : Segment quarter 28 192 224 31 :=
  Segment.checked 192 224 31 [
    ⟨18, [⟨0,13⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment028_224 : Segment quarter 28 224 256 0 :=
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
theorem segment028_256 : Segment quarter 28 256 288 0 :=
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
theorem segment028_288 : Segment quarter 28 288 320 4683 :=
  Segment.checked 288 320 4683 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨34, [⟨0,32⟩]⟩,
    ⟨48, [⟨0,53⟩]⟩, ⟨57, [⟨0,67⟩]⟩,
    ⟨65, [⟨0,79⟩]⟩, ⟨71, [⟨0,90⟩]⟩,
    ⟨76, [⟨0,99⟩]⟩, ⟨80, [⟨0,107⟩]⟩,
    ⟨84, [⟨0,115⟩]⟩, ⟨87, [⟨0,122⟩]⟩,
    ⟨88, [⟨0,129⟩]⟩, ⟨90, [⟨0,135⟩]⟩,
    ⟨90, [⟨0,141⟩]⟩, ⟨90, [⟨0,147⟩]⟩,
    ⟨89, [⟨0,152⟩]⟩, ⟨87, [⟨0,158⟩]⟩,
    ⟨85, [⟨0,162⟩]⟩, ⟨82, [⟨0,167⟩]⟩,
    ⟨79, [⟨4,172⟩]⟩, ⟨74, [⟨8,176⟩]⟩,
    ⟨69, [⟨9,180⟩]⟩, ⟨63, [⟨10,184⟩]⟩,
    ⟨55, [⟨10,188⟩]⟩,
    ⟨46, [⟨11,191⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_320 : Segment quarter 28 320 352 5547 :=
  Segment.checked 320 352 5547 [
    ⟨33, [⟨11,195⟩]⟩, ⟨0, [⟨11,198⟩]⟩,
    ⟨0, [⟨11,201⟩]⟩, ⟨0, [⟨10,204⟩]⟩,
    ⟨0, [⟨11,206⟩]⟩, ⟨0, [⟨11,209⟩]⟩,
    ⟨0, [⟨12,211⟩]⟩, ⟨0, [⟨13,213⟩]⟩,
    ⟨0, [⟨15,216⟩]⟩, ⟨0, [⟨17,217⟩]⟩,
    ⟨0, [⟨19,219⟩]⟩, ⟨0, [⟨22,221⟩]⟩,
    ⟨0, [⟨24,222⟩]⟩, ⟨0, [⟨27,224⟩]⟩,
    ⟨0, [⟨30,225⟩]⟩, ⟨0, [⟨34,226⟩]⟩,
    ⟨0, [⟨37,226⟩]⟩, ⟨0, [⟨41,227⟩]⟩,
    ⟨0, [⟨45,228⟩]⟩, ⟨0, [⟨49,228⟩]⟩,
    ⟨0, [⟨53,228⟩]⟩, ⟨0, [⟨58,228⟩]⟩,
    ⟨0, [⟨63,227⟩]⟩, ⟨0, [⟨68,226⟩]⟩,
    ⟨0, [⟨73,225⟩]⟩, ⟨0, [⟨78,224⟩]⟩,
    ⟨0, [⟨84,222⟩]⟩, ⟨0, [⟨90,220⟩]⟩,
    ⟨0, [⟨97,217⟩]⟩, ⟨0, [⟨104,214⟩]⟩,
    ⟨0, [⟨112,211⟩]⟩,
    ⟨0, [⟨120,206⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_352 : Segment quarter 28 352 384 118 :=
  Segment.checked 352 384 118 [
    ⟨0, [⟨130,200⟩]⟩, ⟨0, [⟨143,191⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment028_384 : Segment quarter 28 384 416 5173 :=
  Segment.checked 384 416 5173 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨64, [⟨0,73⟩]⟩, ⟨82, [⟨0,94⟩]⟩,
    ⟨97, [⟨0,111⟩]⟩, ⟨110, [⟨0,126⟩]⟩,
    ⟨121, [⟨0,139⟩]⟩, ⟨132, [⟨0,151⟩]⟩,
    ⟨141, [⟨0,162⟩]⟩, ⟨150, [⟨0,173⟩]⟩,
    ⟨159, [⟨0,182⟩]⟩, ⟨166, [⟨0,192⟩]⟩,
    ⟨174, [⟨0,201⟩]⟩, ⟨181, [⟨0,209⟩]⟩,
    ⟨187, [⟨0,217⟩]⟩, ⟨194, [⟨0,225⟩]⟩,
    ⟨199, [⟨0,233⟩]⟩,
    ⟨205, [⟨0,240⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_416 : Segment quarter 28 416 448 18733 :=
  Segment.checked 416 448 18733 [
    ⟨210, [⟨0,248⟩]⟩, ⟨215, [⟨0,255⟩]⟩,
    ⟨220, [⟨0,261⟩]⟩, ⟨224, [⟨0,268⟩]⟩,
    ⟨228, [⟨0,275⟩]⟩, ⟨232, [⟨0,281⟩]⟩,
    ⟨236, [⟨0,287⟩]⟩, ⟨239, [⟨0,293⟩]⟩,
    ⟨243, [⟨0,299⟩]⟩, ⟨246, [⟨0,305⟩]⟩,
    ⟨248, [⟨0,311⟩]⟩, ⟨251, [⟨0,316⟩]⟩,
    ⟨253, [⟨0,322⟩]⟩, ⟨255, [⟨0,327⟩]⟩,
    ⟨257, [⟨0,332⟩]⟩, ⟨258, [⟨0,338⟩]⟩,
    ⟨260, [⟨0,343⟩]⟩, ⟨261, [⟨0,348⟩]⟩,
    ⟨262, [⟨0,353⟩]⟩, ⟨262, [⟨0,358⟩]⟩,
    ⟨263, [⟨0,362⟩]⟩, ⟨263, [⟨0,367⟩]⟩,
    ⟨263, [⟨0,372⟩]⟩, ⟨262, [⟨0,376⟩]⟩,
    ⟨262, [⟨0,381⟩]⟩, ⟨261, [⟨0,385⟩]⟩,
    ⟨260, [⟨0,389⟩]⟩, ⟨259, [⟨0,393⟩]⟩,
    ⟨258, [⟨0,398⟩]⟩, ⟨256, [⟨0,402⟩]⟩,
    ⟨254, [⟨0,406⟩]⟩,
    ⟨252, [⟨0,409⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_448 : Segment quarter 28 448 480 20795 :=
  Segment.checked 448 480 20795 [
    ⟨250, [⟨0,413⟩]⟩, ⟨248, [⟨0,417⟩]⟩,
    ⟨245, [⟨0,421⟩]⟩, ⟨243, [⟨0,424⟩]⟩,
    ⟨240, [⟨0,428⟩]⟩, ⟨237, [⟨0,431⟩]⟩,
    ⟨234, [⟨0,435⟩]⟩, ⟨231, [⟨0,438⟩]⟩,
    ⟨227, [⟨0,441⟩]⟩, ⟨223, [⟨0,444⟩]⟩,
    ⟨220, [⟨0,447⟩]⟩, ⟨216, [⟨0,450⟩]⟩,
    ⟨211, [⟨0,453⟩]⟩, ⟨207, [⟨0,456⟩]⟩,
    ⟨203, [⟨0,459⟩]⟩, ⟨198, [⟨0,462⟩]⟩,
    ⟨194, [⟨0,464⟩]⟩, ⟨189, [⟨0,467⟩]⟩,
    ⟨184, [⟨0,469⟩]⟩, ⟨179, [⟨0,472⟩]⟩,
    ⟨173, [⟨0,474⟩]⟩, ⟨168, [⟨0,477⟩]⟩,
    ⟨163, [⟨0,479⟩]⟩, ⟨157, [⟨0,481⟩]⟩,
    ⟨151, [⟨0,483⟩]⟩, ⟨145, [⟨0,485⟩]⟩,
    ⟨139, [⟨0,487⟩]⟩, ⟨133, [⟨0,489⟩]⟩,
    ⟨127, [⟨0,490⟩]⟩, ⟨121, [⟨0,492⟩]⟩,
    ⟨115, [⟨0,493⟩]⟩,
    ⟨108, [⟨0,495⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment028_480 : Segment quarter 28 480 512 16532 :=
  Segment.checked 480 512 16532 [
    ⟨101, [⟨0,496⟩]⟩, ⟨95, [⟨0,498⟩]⟩,
    ⟨88, [⟨0,499⟩]⟩, ⟨81, [⟨0,500⟩]⟩,
    ⟨74, [⟨7,501⟩]⟩, ⟨67, [⟨17,502⟩]⟩,
    ⟨59, [⟨21,503⟩]⟩, ⟨52, [⟨24,504⟩]⟩,
    ⟨44, [⟨25,505⟩]⟩, ⟨36, [⟨26,506⟩]⟩,
    ⟨26, [⟨27,506⟩]⟩, ⟨15, [⟨28,507⟩]⟩,
    ⟨0, [⟨29,508⟩]⟩, ⟨0, [⟨30,508⟩]⟩,
    ⟨0, [⟨32,508⟩]⟩, ⟨0, [⟨34,508⟩]⟩,
    ⟨0, [⟨36,509⟩]⟩, ⟨0, [⟨39,509⟩]⟩,
    ⟨0, [⟨42,509⟩]⟩, ⟨0, [⟨45,508⟩]⟩,
    ⟨0, [⟨49,508⟩]⟩, ⟨6, [⟨52,508⟩]⟩,
    ⟨21, [⟨56,508⟩]⟩, ⟨31, [⟨60,507⟩]⟩,
    ⟨40, [⟨63,507⟩]⟩, ⟨48, [⟨66,506⟩]⟩,
    ⟨56, [⟨0,19⟩, ⟨68,505⟩]⟩, ⟨63, [⟨0,30⟩, ⟨70,504⟩]⟩,
    ⟨71, [⟨0,39⟩, ⟨70,504⟩]⟩, ⟨78, [⟨0,48⟩, ⟨70,503⟩]⟩,
    ⟨85, [⟨0,62⟩, ⟨66,96⟩, ⟨96,502⟩]⟩,
    ⟨92, [⟨0,72⟩, ⟨72,96⟩, ⟨96,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row028 : Segment quarter 28 0 512 147278 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment028_000 segment028_032) (Segment.join segment028_064 segment028_096)) (Segment.join (Segment.join segment028_128 segment028_160) (Segment.join segment028_192 segment028_224))) (Segment.join (Segment.join (Segment.join segment028_256 segment028_288) (Segment.join segment028_320 segment028_352)) (Segment.join (Segment.join segment028_384 segment028_416) (Segment.join segment028_448 segment028_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_000 : Segment quarter 29 0 32 21081 :=
  Segment.checked 0 32 21081 [
    ⟨102, [⟨0,48⟩, ⟨48,96⟩, ⟨96,499⟩]⟩, ⟨109, [⟨0,48⟩, ⟨48,96⟩, ⟨96,497⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨122, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,384⟩, ⟨384,492⟩]⟩,
    ⟨141, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩, ⟨160, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩,
    ⟨166, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩, ⟨171, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩,
    ⟨177, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩, ⟨183, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩,
    ⟨188, [⟨0,192⟩, ⟨192,475⟩]⟩, ⟨193, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨204, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,427⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_032 : Segment quarter 29 32 64 20260 :=
  Segment.checked 32 64 20260 [
    ⟨262, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,413⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,402⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,398⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,394⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,386⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,382⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,365⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,357⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨277, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨275, [⟨0,324⟩, ⟨324,333⟩]⟩, ⟨273, [⟨0,329⟩]⟩,
    ⟨271, [⟨0,324⟩]⟩, ⟨269, [⟨0,319⟩]⟩,
    ⟨266, [⟨0,314⟩]⟩, ⟨264, [⟨0,309⟩]⟩,
    ⟨261, [⟨0,303⟩]⟩, ⟨258, [⟨0,298⟩]⟩,
    ⟨254, [⟨0,293⟩]⟩,
    ⟨251, [⟨0,287⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_064 : Segment quarter 29 64 96 9284 :=
  Segment.checked 64 96 9284 [
    ⟨247, [⟨0,282⟩]⟩, ⟨243, [⟨0,276⟩]⟩,
    ⟨239, [⟨0,270⟩]⟩, ⟨235, [⟨0,264⟩]⟩,
    ⟨230, [⟨0,258⟩]⟩, ⟨225, [⟨0,252⟩]⟩,
    ⟨220, [⟨0,246⟩]⟩, ⟨215, [⟨0,239⟩]⟩,
    ⟨209, [⟨0,233⟩]⟩, ⟨203, [⟨0,226⟩]⟩,
    ⟨197, [⟨0,219⟩]⟩, ⟨191, [⟨0,212⟩]⟩,
    ⟨184, [⟨0,204⟩]⟩, ⟨177, [⟨0,196⟩]⟩,
    ⟨170, [⟨0,188⟩]⟩, ⟨162, [⟨0,180⟩]⟩,
    ⟨154, [⟨0,171⟩]⟩, ⟨145, [⟨0,162⟩]⟩,
    ⟨136, [⟨0,152⟩]⟩, ⟨126, [⟨0,141⟩]⟩,
    ⟨115, [⟨0,129⟩]⟩, ⟨104, [⟨0,117⟩]⟩,
    ⟨91, [⟨0,102⟩]⟩, ⟨76, [⟨0,86⟩]⟩,
    ⟨58, [⟨0,65⟩]⟩, ⟨30, [⟨0,32⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_096 : Segment quarter 29 96 128 5287 :=
  Segment.checked 96 128 5287 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨218,266⟩]⟩, ⟨0, [⟨205,276⟩]⟩,
    ⟨0, [⟨195,283⟩]⟩, ⟨0, [⟨187,289⟩]⟩,
    ⟨0, [⟨179,294⟩]⟩, ⟨0, [⟨172,299⟩]⟩,
    ⟨0, [⟨165,303⟩]⟩, ⟨0, [⟨159,306⟩]⟩,
    ⟨0, [⟨153,310⟩]⟩, ⟨0, [⟨147,313⟩]⟩,
    ⟨0, [⟨141,315⟩]⟩, ⟨0, [⟨136,318⟩]⟩,
    ⟨0, [⟨130,320⟩]⟩, ⟨0, [⟨125,322⟩]⟩,
    ⟨0, [⟨120,324⟩]⟩, ⟨0, [⟨115,326⟩]⟩,
    ⟨0, [⟨110,327⟩]⟩, ⟨0, [⟨105,329⟩]⟩,
    ⟨0, [⟨100,330⟩]⟩, ⟨0, [⟨96,331⟩]⟩,
    ⟨0, [⟨91,332⟩]⟩, ⟨0, [⟨87,333⟩]⟩,
    ⟨0, [⟨83,334⟩]⟩, ⟨0, [⟨78,335⟩]⟩,
    ⟨0, [⟨74,335⟩]⟩, ⟨0, [⟨70,335⟩]⟩,
    ⟨0, [⟨66,336⟩]⟩,
    ⟨0, [⟨63,336⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_128 : Segment quarter 29 128 160 10031 :=
  Segment.checked 128 160 10031 [
    ⟨0, [⟨59,336⟩]⟩, ⟨0, [⟨55,336⟩]⟩,
    ⟨0, [⟨51,335⟩]⟩, ⟨0, [⟨48,335⟩]⟩,
    ⟨0, [⟨45,334⟩]⟩, ⟨0, [⟨41,334⟩]⟩,
    ⟨0, [⟨38,333⟩]⟩, ⟨0, [⟨35,332⟩]⟩,
    ⟨0, [⟨32,331⟩]⟩, ⟨0, [⟨29,330⟩]⟩,
    ⟨0, [⟨26,329⟩]⟩, ⟨0, [⟨24,328⟩]⟩,
    ⟨0, [⟨21,326⟩]⟩, ⟨0, [⟨19,325⟩]⟩,
    ⟨0, [⟨17,323⟩]⟩, ⟨0, [⟨15,322⟩]⟩,
    ⟨0, [⟨13,320⟩]⟩, ⟨0, [⟨11,318⟩]⟩,
    ⟨0, [⟨10,316⟩]⟩, ⟨0, [⟨9,314⟩]⟩,
    ⟨0, [⟨9,312⟩]⟩, ⟨0, [⟨8,309⟩]⟩,
    ⟨0, [⟨8,307⟩]⟩, ⟨0, [⟨8,304⟩]⟩,
    ⟨31, [⟨8,302⟩]⟩, ⟨49, [⟨8,299⟩]⟩,
    ⟨62, [⟨8,296⟩]⟩, ⟨73, [⟨7,293⟩]⟩,
    ⟨82, [⟨6,290⟩]⟩, ⟨90, [⟨4,286⟩]⟩,
    ⟨96, [⟨0,283⟩]⟩,
    ⟨103, [⟨0,279⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_160 : Segment quarter 29 160 192 9809 :=
  Segment.checked 160 192 9809 [
    ⟨108, [⟨0,276⟩]⟩, ⟨113, [⟨0,272⟩]⟩,
    ⟨117, [⟨0,268⟩]⟩, ⟨121, [⟨0,264⟩]⟩,
    ⟨125, [⟨0,260⟩]⟩, ⟨128, [⟨0,256⟩]⟩,
    ⟨131, [⟨0,251⟩]⟩, ⟨133, [⟨0,247⟩]⟩,
    ⟨135, [⟨0,242⟩]⟩, ⟨137, [⟨0,237⟩]⟩,
    ⟨138, [⟨0,232⟩]⟩, ⟨139, [⟨0,227⟩]⟩,
    ⟨140, [⟨0,222⟩]⟩, ⟨140, [⟨0,216⟩]⟩,
    ⟨139, [⟨0,211⟩]⟩, ⟨138, [⟨0,205⟩]⟩,
    ⟨137, [⟨0,199⟩]⟩, ⟨135, [⟨0,192⟩]⟩,
    ⟨133, [⟨0,186⟩]⟩, ⟨130, [⟨0,179⟩]⟩,
    ⟨127, [⟨0,172⟩]⟩, ⟨124, [⟨0,164⟩]⟩,
    ⟨120, [⟨0,156⟩]⟩, ⟨115, [⟨0,148⟩]⟩,
    ⟨110, [⟨0,139⟩]⟩, ⟨104, [⟨0,130⟩]⟩,
    ⟨97, [⟨0,120⟩]⟩, ⟨89, [⟨0,108⟩]⟩,
    ⟨80, [⟨0,96⟩]⟩, ⟨70, [⟨0,82⟩]⟩,
    ⟨56, [⟨0,65⟩]⟩,
    ⟨37, [⟨0,41⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_192 : Segment quarter 29 192 224 0 :=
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
theorem segment029_224 : Segment quarter 29 224 256 0 :=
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
theorem segment029_256 : Segment quarter 29 256 288 0 :=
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
theorem segment029_288 : Segment quarter 29 288 320 4725 :=
  Segment.checked 288 320 4725 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨21, []⟩, ⟨40, [⟨0,41⟩]⟩,
    ⟨52, [⟨0,59⟩]⟩, ⟨60, [⟨0,72⟩]⟩,
    ⟨67, [⟨0,83⟩]⟩, ⟨73, [⟨0,93⟩]⟩,
    ⟨78, [⟨0,102⟩]⟩, ⟨81, [⟨0,110⟩]⟩,
    ⟨84, [⟨0,117⟩]⟩, ⟨87, [⟨0,124⟩]⟩,
    ⟨88, [⟨0,131⟩]⟩, ⟨89, [⟨0,137⟩]⟩,
    ⟨89, [⟨0,143⟩]⟩, ⟨88, [⟨0,148⟩]⟩,
    ⟨87, [⟨0,154⟩]⟩, ⟨85, [⟨0,159⟩]⟩,
    ⟨83, [⟨0,164⟩]⟩, ⟨79, [⟨2,168⟩]⟩,
    ⟨75, [⟨7,172⟩]⟩, ⟨71, [⟨9,177⟩]⟩,
    ⟨65, [⟨10,181⟩]⟩, ⟨58, [⟨10,184⟩]⟩,
    ⟨49, [⟨11,188⟩]⟩,
    ⟨37, [⟨11,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_320 : Segment quarter 29 320 352 5372 :=
  Segment.checked 320 352 5372 [
    ⟨18, [⟨11,195⟩]⟩, ⟨0, [⟨11,198⟩]⟩,
    ⟨0, [⟨11,201⟩]⟩, ⟨0, [⟨11,204⟩]⟩,
    ⟨0, [⟨11,206⟩]⟩, ⟨0, [⟨12,209⟩]⟩,
    ⟨0, [⟨13,211⟩]⟩, ⟨0, [⟨14,213⟩]⟩,
    ⟨0, [⟨16,215⟩]⟩, ⟨0, [⟨18,217⟩]⟩,
    ⟨0, [⟨21,218⟩]⟩, ⟨0, [⟨24,220⟩]⟩,
    ⟨0, [⟨26,221⟩]⟩, ⟨0, [⟨30,222⟩]⟩,
    ⟨0, [⟨33,223⟩]⟩, ⟨0, [⟨36,224⟩]⟩,
    ⟨0, [⟨40,225⟩]⟩, ⟨0, [⟨44,225⟩]⟩,
    ⟨0, [⟨48,226⟩]⟩, ⟨0, [⟨52,226⟩]⟩,
    ⟨0, [⟨57,225⟩]⟩, ⟨0, [⟨61,225⟩]⟩,
    ⟨0, [⟨66,224⟩]⟩, ⟨0, [⟨72,223⟩]⟩,
    ⟨0, [⟨77,222⟩]⟩, ⟨0, [⟨83,220⟩]⟩,
    ⟨0, [⟨89,218⟩]⟩, ⟨0, [⟨95,216⟩]⟩,
    ⟨0, [⟨102,213⟩]⟩, ⟨0, [⟨110,209⟩]⟩,
    ⟨0, [⟨119,204⟩]⟩,
    ⟨0, [⟨129,198⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_352 : Segment quarter 29 352 384 48 :=
  Segment.checked 352 384 48 [
    ⟨0, [⟨141,189⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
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
theorem segment029_384 : Segment quarter 29 384 416 5334 :=
  Segment.checked 384 416 5334 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨51, [⟨0,57⟩]⟩,
    ⟨72, [⟨0,82⟩]⟩, ⟨89, [⟨0,101⟩]⟩,
    ⟨102, [⟨0,117⟩]⟩, ⟨115, [⟨0,131⟩]⟩,
    ⟨126, [⟨0,144⟩]⟩, ⟨136, [⟨0,156⟩]⟩,
    ⟨145, [⟨0,166⟩]⟩, ⟨154, [⟨0,177⟩]⟩,
    ⟨162, [⟨0,186⟩]⟩, ⟨169, [⟨0,195⟩]⟩,
    ⟨177, [⟨0,204⟩]⟩, ⟨183, [⟨0,213⟩]⟩,
    ⟨190, [⟨0,221⟩]⟩, ⟨196, [⟨0,229⟩]⟩,
    ⟨202, [⟨0,236⟩]⟩,
    ⟨207, [⟨0,243⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_416 : Segment quarter 29 416 448 18812 :=
  Segment.checked 416 448 18812 [
    ⟨212, [⟨0,251⟩]⟩, ⟨217, [⟨0,258⟩]⟩,
    ⟨222, [⟨0,264⟩]⟩, ⟨226, [⟨0,271⟩]⟩,
    ⟨230, [⟨0,277⟩]⟩, ⟨234, [⟨0,284⟩]⟩,
    ⟨237, [⟨0,290⟩]⟩, ⟨241, [⟨0,296⟩]⟩,
    ⟨244, [⟨0,302⟩]⟩, ⟨246, [⟨0,307⟩]⟩,
    ⟨249, [⟨0,313⟩]⟩, ⟨251, [⟨0,319⟩]⟩,
    ⟨254, [⟨0,324⟩]⟩, ⟨255, [⟨0,329⟩]⟩,
    ⟨257, [⟨0,335⟩]⟩, ⟨259, [⟨0,340⟩]⟩,
    ⟨260, [⟨0,345⟩]⟩, ⟨261, [⟨0,350⟩]⟩,
    ⟨262, [⟨0,355⟩]⟩, ⟨262, [⟨0,360⟩]⟩,
    ⟨263, [⟨0,364⟩]⟩, ⟨263, [⟨0,369⟩]⟩,
    ⟨262, [⟨0,374⟩]⟩, ⟨262, [⟨0,378⟩]⟩,
    ⟨261, [⟨0,382⟩]⟩, ⟨260, [⟨0,387⟩]⟩,
    ⟨259, [⟨0,391⟩]⟩, ⟨258, [⟨0,395⟩]⟩,
    ⟨256, [⟨0,399⟩]⟩, ⟨255, [⟨0,403⟩]⟩,
    ⟨253, [⟨0,407⟩]⟩,
    ⟨251, [⟨0,411⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_448 : Segment quarter 29 448 480 20749 :=
  Segment.checked 448 480 20749 [
    ⟨249, [⟨0,415⟩]⟩, ⟨246, [⟨0,419⟩]⟩,
    ⟨244, [⟨0,422⟩]⟩, ⟨241, [⟨0,426⟩]⟩,
    ⟨238, [⟨0,429⟩]⟩, ⟨235, [⟨0,433⟩]⟩,
    ⟨232, [⟨0,436⟩]⟩, ⟨228, [⟨0,439⟩]⟩,
    ⟨225, [⟨0,443⟩]⟩, ⟨221, [⟨0,446⟩]⟩,
    ⟨217, [⟨0,449⟩]⟩, ⟨213, [⟨0,452⟩]⟩,
    ⟨209, [⟨0,455⟩]⟩, ⟨205, [⟨0,457⟩]⟩,
    ⟨200, [⟨0,460⟩]⟩, ⟨196, [⟨0,463⟩]⟩,
    ⟨191, [⟨0,466⟩]⟩, ⟨186, [⟨0,468⟩]⟩,
    ⟨181, [⟨0,471⟩]⟩, ⟨176, [⟨0,473⟩]⟩,
    ⟨170, [⟨0,475⟩]⟩, ⟨165, [⟨0,477⟩]⟩,
    ⟨159, [⟨0,480⟩]⟩, ⟨154, [⟨0,482⟩]⟩,
    ⟨148, [⟨0,484⟩]⟩, ⟨142, [⟨0,486⟩]⟩,
    ⟨136, [⟨0,487⟩]⟩, ⟨130, [⟨0,489⟩]⟩,
    ⟨124, [⟨0,491⟩]⟩, ⟨117, [⟨0,493⟩]⟩,
    ⟨111, [⟨0,494⟩]⟩,
    ⟨104, [⟨0,496⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment029_480 : Segment quarter 29 480 512 16518 :=
  Segment.checked 480 512 16518 [
    ⟨98, [⟨0,497⟩]⟩, ⟨91, [⟨0,498⟩]⟩,
    ⟨84, [⟨0,499⟩]⟩, ⟨77, [⟨0,501⟩]⟩,
    ⟨70, [⟨14,502⟩]⟩, ⟨63, [⟨19,503⟩]⟩,
    ⟨55, [⟨22,504⟩]⟩, ⟨47, [⟨24,504⟩]⟩,
    ⟨39, [⟨25,505⟩]⟩, ⟨30, [⟨26,506⟩]⟩,
    ⟨20, [⟨27,507⟩]⟩, ⟨0, [⟨28,507⟩]⟩,
    ⟨0, [⟨29,508⟩]⟩, ⟨0, [⟨30,508⟩]⟩,
    ⟨0, [⟨32,508⟩]⟩, ⟨0, [⟨34,508⟩]⟩,
    ⟨0, [⟨37,509⟩]⟩, ⟨0, [⟨40,509⟩]⟩,
    ⟨0, [⟨43,508⟩]⟩, ⟨0, [⟨47,508⟩]⟩,
    ⟨0, [⟨51,508⟩]⟩, ⟨14, [⟨54,508⟩]⟩,
    ⟨26, [⟨58,507⟩]⟩, ⟨35, [⟨61,507⟩]⟩,
    ⟨44, [⟨65,506⟩]⟩, ⟨52, [⟨0,12⟩, ⟨68,505⟩]⟩,
    ⟨59, [⟨0,25⟩, ⟨70,505⟩]⟩, ⟨67, [⟨0,35⟩, ⟨71,504⟩]⟩,
    ⟨74, [⟨0,44⟩, ⟨71,503⟩]⟩, ⟨81, [⟨0,54⟩, ⟨70,502⟩]⟩,
    ⟨88, [⟨0,60⟩, ⟨60,72⟩, ⟨72,192⟩, ⟨192,501⟩]⟩,
    ⟨95, [⟨0,72⟩, ⟨72,96⟩, ⟨96,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row029 : Segment quarter 29 0 512 147310 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment029_000 segment029_032) (Segment.join segment029_064 segment029_096)) (Segment.join (Segment.join segment029_128 segment029_160) (Segment.join segment029_192 segment029_224))) (Segment.join (Segment.join (Segment.join segment029_256 segment029_288) (Segment.join segment029_320 segment029_352)) (Segment.join (Segment.join segment029_384 segment029_416) (Segment.join segment029_448 segment029_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_000 : Segment quarter 30 0 32 21121 :=
  Segment.checked 0 32 21121 [
    ⟨106, [⟨0,48⟩, ⟨48,96⟩, ⟨96,498⟩]⟩, ⟨112, [⟨0,96⟩, ⟨96,497⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨126, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,480⟩, ⟨480,492⟩]⟩, ⟨138, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩,
    ⟨157, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩, ⟨163, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩,
    ⟨169, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩, ⟨174, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩,
    ⟨180, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩, ⟨185, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩,
    ⟨191, [⟨0,192⟩, ⟨192,473⟩]⟩, ⟨196, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨201, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_032 : Segment quarter 30 32 64 20184 :=
  Segment.checked 32 64 20184 [
    ⟨263, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,415⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,404⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,400⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,396⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,392⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,388⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,384⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,380⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨276, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨274, [⟨0,324⟩, ⟨324,331⟩]⟩, ⟨272, [⟨0,326⟩]⟩,
    ⟨270, [⟨0,321⟩]⟩, ⟨268, [⟨0,316⟩]⟩,
    ⟨265, [⟨0,311⟩]⟩, ⟨263, [⟨0,306⟩]⟩,
    ⟨260, [⟨0,301⟩]⟩, ⟨256, [⟨0,295⟩]⟩,
    ⟨253, [⟨0,290⟩]⟩,
    ⟨249, [⟨0,284⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_064 : Segment quarter 30 64 96 9034 :=
  Segment.checked 64 96 9034 [
    ⟨246, [⟨0,279⟩]⟩, ⟨242, [⟨0,273⟩]⟩,
    ⟨237, [⟨0,267⟩]⟩, ⟨233, [⟨0,261⟩]⟩,
    ⟨228, [⟨0,255⟩]⟩, ⟨223, [⟨0,249⟩]⟩,
    ⟨218, [⟨0,243⟩]⟩, ⟨213, [⟨0,236⟩]⟩,
    ⟨207, [⟨0,230⟩]⟩, ⟨201, [⟨0,223⟩]⟩,
    ⟨195, [⟨0,216⟩]⟩, ⟨188, [⟨0,208⟩]⟩,
    ⟨181, [⟨0,201⟩]⟩, ⟨174, [⟨0,193⟩]⟩,
    ⟨167, [⟨0,185⟩]⟩, ⟨159, [⟨0,176⟩]⟩,
    ⟨150, [⟨0,167⟩]⟩, ⟨141, [⟨0,157⟩]⟩,
    ⟨132, [⟨0,147⟩]⟩, ⟨122, [⟨0,136⟩]⟩,
    ⟨111, [⟨0,124⟩]⟩, ⟨99, [⟨0,111⟩]⟩,
    ⟨85, [⟨0,96⟩]⟩, ⟨69, [⟨0,78⟩]⟩,
    ⟨48, [⟨0,54⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_096 : Segment quarter 30 96 128 5564 :=
  Segment.checked 96 128 5564 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨219,267⟩]⟩,
    ⟨0, [⟨206,277⟩]⟩, ⟨0, [⟨197,284⟩]⟩,
    ⟨0, [⟨188,290⟩]⟩, ⟨0, [⟨180,295⟩]⟩,
    ⟨0, [⟨173,300⟩]⟩, ⟨0, [⟨166,304⟩]⟩,
    ⟨0, [⟨160,307⟩]⟩, ⟨0, [⟨154,311⟩]⟩,
    ⟨0, [⟨148,314⟩]⟩, ⟨0, [⟨142,316⟩]⟩,
    ⟨0, [⟨137,319⟩]⟩, ⟨0, [⟨131,321⟩]⟩,
    ⟨0, [⟨126,323⟩]⟩, ⟨0, [⟨121,325⟩]⟩,
    ⟨0, [⟨116,327⟩]⟩, ⟨0, [⟨111,329⟩]⟩,
    ⟨0, [⟨106,330⟩]⟩, ⟨0, [⟨102,331⟩]⟩,
    ⟨0, [⟨97,333⟩]⟩, ⟨0, [⟨93,334⟩]⟩,
    ⟨0, [⟨88,335⟩]⟩, ⟨0, [⟨84,335⟩]⟩,
    ⟨0, [⟨80,336⟩]⟩, ⟨0, [⟨76,337⟩]⟩,
    ⟨0, [⟨71,337⟩]⟩, ⟨0, [⟨68,337⟩]⟩,
    ⟨0, [⟨64,337⟩]⟩,
    ⟨0, [⟨60,337⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_128 : Segment quarter 30 128 160 10156 :=
  Segment.checked 128 160 10156 [
    ⟨0, [⟨56,337⟩]⟩, ⟨0, [⟨53,337⟩]⟩,
    ⟨0, [⟨49,337⟩]⟩, ⟨0, [⟨46,336⟩]⟩,
    ⟨0, [⟨42,336⟩]⟩, ⟨0, [⟨39,335⟩]⟩,
    ⟨0, [⟨36,334⟩]⟩, ⟨0, [⟨33,333⟩]⟩,
    ⟨0, [⟨30,332⟩]⟩, ⟨0, [⟨27,331⟩]⟩,
    ⟨0, [⟨25,330⟩]⟩, ⟨0, [⟨22,328⟩]⟩,
    ⟨0, [⟨20,327⟩]⟩, ⟨0, [⟨17,325⟩]⟩,
    ⟨0, [⟨15,324⟩]⟩, ⟨0, [⟨14,322⟩]⟩,
    ⟨0, [⟨12,320⟩]⟩, ⟨0, [⟨11,318⟩]⟩,
    ⟨0, [⟨10,316⟩]⟩, ⟨0, [⟨9,314⟩]⟩,
    ⟨0, [⟨8,312⟩]⟩, ⟨0, [⟨8,309⟩]⟩,
    ⟨0, [⟨8,307⟩]⟩, ⟨21, [⟨8,304⟩]⟩,
    ⟨44, [⟨8,301⟩]⟩, ⟨59, [⟨8,299⟩]⟩,
    ⟨70, [⟨8,296⟩]⟩, ⟨79, [⟨7,292⟩]⟩,
    ⟨87, [⟨5,289⟩]⟩, ⟨94, [⟨0,286⟩]⟩,
    ⟨101, [⟨0,282⟩]⟩,
    ⟨107, [⟨0,279⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_160 : Segment quarter 30 160 192 9713 :=
  Segment.checked 160 192 9713 [
    ⟨112, [⟨0,275⟩]⟩, ⟨116, [⟨0,271⟩]⟩,
    ⟨120, [⟨0,267⟩]⟩, ⟨124, [⟨0,263⟩]⟩,
    ⟨127, [⟨0,259⟩]⟩, ⟨130, [⟨0,255⟩]⟩,
    ⟨133, [⟨0,250⟩]⟩, ⟨135, [⟨0,246⟩]⟩,
    ⟨137, [⟨0,241⟩]⟩, ⟨138, [⟨0,236⟩]⟩,
    ⟨139, [⟨0,231⟩]⟩, ⟨140, [⟨0,226⟩]⟩,
    ⟨141, [⟨0,220⟩]⟩, ⟨140, [⟨0,215⟩]⟩,
    ⟨140, [⟨0,209⟩]⟩, ⟨139, [⟨0,203⟩]⟩,
    ⟨137, [⟨0,197⟩]⟩, ⟨135, [⟨0,190⟩]⟩,
    ⟨133, [⟨0,184⟩]⟩, ⟨130, [⟨0,177⟩]⟩,
    ⟨127, [⟨0,169⟩]⟩, ⟨123, [⟨0,162⟩]⟩,
    ⟨118, [⟨0,154⟩]⟩, ⟨114, [⟨0,145⟩]⟩,
    ⟨108, [⟨0,136⟩]⟩, ⟨102, [⟨0,126⟩]⟩,
    ⟨95, [⟨0,116⟩]⟩, ⟨86, [⟨0,104⟩]⟩,
    ⟨77, [⟨0,91⟩]⟩, ⟨65, [⟨0,76⟩]⟩,
    ⟨50, [⟨0,56⟩]⟩,
    ⟨26, [⟨0,26⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_192 : Segment quarter 30 192 224 0 :=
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
theorem segment030_224 : Segment quarter 30 224 256 0 :=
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
theorem segment030_256 : Segment quarter 30 256 288 0 :=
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
theorem segment030_288 : Segment quarter 30 288 320 4766 :=
  Segment.checked 288 320 4766 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨30, [⟨0,24⟩]⟩, ⟨45, [⟨0,49⟩]⟩,
    ⟨55, [⟨0,64⟩]⟩, ⟨63, [⟨0,76⟩]⟩,
    ⟨69, [⟨0,87⟩]⟩, ⟨74, [⟨0,96⟩]⟩,
    ⟨79, [⟨0,105⟩]⟩, ⟨82, [⟨0,112⟩]⟩,
    ⟨85, [⟨0,120⟩]⟩, ⟨87, [⟨0,126⟩]⟩,
    ⟨88, [⟨0,133⟩]⟩, ⟨88, [⟨0,139⟩]⟩,
    ⟨88, [⟨0,144⟩]⟩, ⟨87, [⟨0,150⟩]⟩,
    ⟨85, [⟨0,155⟩]⟩, ⟨83, [⟨0,160⟩]⟩,
    ⟨80, [⟨0,165⟩]⟩, ⟨76, [⟨6,169⟩]⟩,
    ⟨72, [⟨8,173⟩]⟩, ⟨67, [⟨10,177⟩]⟩,
    ⟨60, [⟨10,181⟩]⟩, ⟨52, [⟨11,185⟩]⟩,
    ⟨42, [⟨11,188⟩]⟩,
    ⟨26, [⟨11,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_320 : Segment quarter 30 320 352 5172 :=
  Segment.checked 320 352 5172 [
    ⟨0, [⟨11,195⟩]⟩, ⟨0, [⟨11,198⟩]⟩,
    ⟨0, [⟨11,201⟩]⟩, ⟨0, [⟨11,203⟩]⟩,
    ⟨0, [⟨12,206⟩]⟩, ⟨0, [⟨13,208⟩]⟩,
    ⟨0, [⟨14,210⟩]⟩, ⟨0, [⟨16,212⟩]⟩,
    ⟨0, [⟨18,214⟩]⟩, ⟨0, [⟨20,216⟩]⟩,
    ⟨0, [⟨23,217⟩]⟩, ⟨0, [⟨26,219⟩]⟩,
    ⟨0, [⟨29,220⟩]⟩, ⟨0, [⟨32,221⟩]⟩,
    ⟨0, [⟨35,222⟩]⟩, ⟨0, [⟨39,223⟩]⟩,
    ⟨0, [⟨43,223⟩]⟩, ⟨0, [⟨47,224⟩]⟩,
    ⟨0, [⟨51,224⟩]⟩, ⟨0, [⟨56,223⟩]⟩,
    ⟨0, [⟨60,223⟩]⟩, ⟨0, [⟨65,222⟩]⟩,
    ⟨0, [⟨70,221⟩]⟩, ⟨0, [⟨76,220⟩]⟩,
    ⟨0, [⟨82,218⟩]⟩, ⟨0, [⟨88,216⟩]⟩,
    ⟨0, [⟨94,214⟩]⟩, ⟨0, [⟨101,211⟩]⟩,
    ⟨0, [⟨109,207⟩]⟩, ⟨0, [⟨117,203⟩]⟩,
    ⟨0, [⟨127,197⟩]⟩,
    ⟨0, [⟨140,188⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_352 : Segment quarter 30 352 384 0 :=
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
theorem segment030_384 : Segment quarter 30 384 416 5548 :=
  Segment.checked 384 416 5548 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,35⟩]⟩, ⟨60, [⟨0,68⟩]⟩,
    ⟨79, [⟨0,90⟩]⟩, ⟨94, [⟨0,108⟩]⟩,
    ⟨108, [⟨0,123⟩]⟩, ⟨119, [⟨0,137⟩]⟩,
    ⟨130, [⟨0,149⟩]⟩, ⟨140, [⟨0,160⟩]⟩,
    ⟨149, [⟨0,171⟩]⟩, ⟨157, [⟨0,181⟩]⟩,
    ⟨165, [⟨0,190⟩]⟩, ⟨172, [⟨0,199⟩]⟩,
    ⟨179, [⟨0,208⟩]⟩, ⟨186, [⟨0,216⟩]⟩,
    ⟨192, [⟨0,224⟩]⟩, ⟨198, [⟨0,232⟩]⟩,
    ⟨204, [⟨0,239⟩]⟩,
    ⟨209, [⟨0,246⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_416 : Segment quarter 30 416 448 18886 :=
  Segment.checked 416 448 18886 [
    ⟨214, [⟨0,254⟩]⟩, ⟨219, [⟨0,260⟩]⟩,
    ⟨223, [⟨0,267⟩]⟩, ⟨227, [⟨0,274⟩]⟩,
    ⟨231, [⟨0,280⟩]⟩, ⟨235, [⟨0,286⟩]⟩,
    ⟨238, [⟨0,292⟩]⟩, ⟨242, [⟨0,298⟩]⟩,
    ⟨245, [⟨0,304⟩]⟩, ⟨247, [⟨0,310⟩]⟩,
    ⟨250, [⟨0,316⟩]⟩, ⟨252, [⟨0,321⟩]⟩,
    ⟨254, [⟨0,326⟩]⟩, ⟨256, [⟨0,332⟩]⟩,
    ⟨257, [⟨0,337⟩]⟩, ⟨259, [⟨0,342⟩]⟩,
    ⟨260, [⟨0,347⟩]⟩, ⟨261, [⟨0,352⟩]⟩,
    ⟨262, [⟨0,357⟩]⟩, ⟨262, [⟨0,362⟩]⟩,
    ⟨262, [⟨0,366⟩]⟩, ⟨262, [⟨0,371⟩]⟩,
    ⟨262, [⟨0,376⟩]⟩, ⟨261, [⟨0,380⟩]⟩,
    ⟨260, [⟨0,384⟩]⟩, ⟨259, [⟨0,389⟩]⟩,
    ⟨258, [⟨0,393⟩]⟩, ⟨257, [⟨0,397⟩]⟩,
    ⟨255, [⟨0,401⟩]⟩, ⟨254, [⟨0,405⟩]⟩,
    ⟨252, [⟨0,409⟩]⟩,
    ⟨249, [⟨0,413⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_448 : Segment quarter 30 448 480 20694 :=
  Segment.checked 448 480 20694 [
    ⟨247, [⟨0,417⟩]⟩, ⟨245, [⟨0,420⟩]⟩,
    ⟨242, [⟨0,424⟩]⟩, ⟨239, [⟨0,427⟩]⟩,
    ⟨236, [⟨0,431⟩]⟩, ⟨233, [⟨0,434⟩]⟩,
    ⟨230, [⟨0,438⟩]⟩, ⟨226, [⟨0,441⟩]⟩,
    ⟨223, [⟨0,444⟩]⟩, ⟨219, [⟨0,447⟩]⟩,
    ⟨215, [⟨0,450⟩]⟩, ⟨211, [⟨0,453⟩]⟩,
    ⟨206, [⟨0,456⟩]⟩, ⟨202, [⟨0,459⟩]⟩,
    ⟨197, [⟨0,461⟩]⟩, ⟨193, [⟨0,464⟩]⟩,
    ⟨188, [⟨0,467⟩]⟩, ⟨183, [⟨0,469⟩]⟩,
    ⟨178, [⟨0,472⟩]⟩, ⟨173, [⟨0,474⟩]⟩,
    ⟨167, [⟨0,476⟩]⟩, ⟨162, [⟨0,478⟩]⟩,
    ⟨156, [⟨0,480⟩]⟩, ⟨150, [⟨0,482⟩]⟩,
    ⟨145, [⟨0,484⟩]⟩, ⟨139, [⟨0,486⟩]⟩,
    ⟨133, [⟨0,488⟩]⟩, ⟨126, [⟨0,490⟩]⟩,
    ⟨120, [⟨0,492⟩]⟩, ⟨114, [⟨0,493⟩]⟩,
    ⟨107, [⟨0,495⟩]⟩,
    ⟨101, [⟨0,496⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment030_480 : Segment quarter 30 480 512 16490 :=
  Segment.checked 480 512 16490 [
    ⟨94, [⟨0,497⟩]⟩, ⟨87, [⟨0,499⟩]⟩,
    ⟨80, [⟨0,500⟩]⟩, ⟨73, [⟨10,501⟩]⟩,
    ⟨66, [⟨17,502⟩]⟩, ⟨58, [⟨21,503⟩]⟩,
    ⟨50, [⟨23,504⟩]⟩, ⟨42, [⟨24,505⟩]⟩,
    ⟨34, [⟨25,505⟩]⟩, ⟨24, [⟨26,506⟩]⟩,
    ⟨10, [⟨27,507⟩]⟩, ⟨0, [⟨28,507⟩]⟩,
    ⟨0, [⟨29,508⟩]⟩, ⟨0, [⟨31,508⟩]⟩,
    ⟨0, [⟨33,508⟩]⟩, ⟨0, [⟨35,508⟩]⟩,
    ⟨0, [⟨38,508⟩]⟩, ⟨0, [⟨41,508⟩]⟩,
    ⟨0, [⟨45,508⟩]⟩, ⟨0, [⟨49,508⟩]⟩,
    ⟨0, [⟨52,508⟩]⟩, ⟨20, [⟨56,507⟩]⟩,
    ⟨30, [⟨60,507⟩]⟩, ⟨39, [⟨63,506⟩]⟩,
    ⟨48, [⟨67,506⟩]⟩, ⟨55, [⟨0,20⟩, ⟨69,505⟩]⟩,
    ⟨63, [⟨0,31⟩, ⟨71,504⟩]⟩, ⟨70, [⟨0,40⟩, ⟨72,503⟩]⟩,
    ⟨78, [⟨0,49⟩, ⟨72,502⟩]⟩, ⟨85, [⟨0,59⟩, ⟨70,96⟩, ⟨96,501⟩]⟩,
    ⟨92, [⟨0,72⟩, ⟨72,96⟩, ⟨96,500⟩]⟩,
    ⟨99, [⟨0,72⟩, ⟨72,96⟩, ⟨96,499⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row030 : Segment quarter 30 0 512 147328 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment030_000 segment030_032) (Segment.join segment030_064 segment030_096)) (Segment.join (Segment.join segment030_128 segment030_160) (Segment.join segment030_192 segment030_224))) (Segment.join (Segment.join (Segment.join segment030_256 segment030_288) (Segment.join segment030_320 segment030_352)) (Segment.join (Segment.join segment030_384 segment030_416) (Segment.join segment030_448 segment030_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_000 : Segment quarter 31 0 32 21161 :=
  Segment.checked 0 32 21161 [
    ⟨109, [⟨0,48⟩, ⟨48,96⟩, ⟨96,497⟩]⟩, ⟨116, [⟨0,96⟩, ⟨96,496⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨129, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩, ⟨142, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩, ⟨166, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩,
    ⟨172, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩, ⟨177, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩,
    ⟨183, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩, ⟨188, [⟨0,192⟩, ⟨192,474⟩]⟩,
    ⟨194, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨199, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨204, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨209, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,423⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_032 : Segment quarter 31 32 64 20118 :=
  Segment.checked 32 64 20118 [
    ⟨265, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,413⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,402⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,398⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,394⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,390⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,386⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,356⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨276, [⟨0,324⟩, ⟨324,333⟩]⟩,
    ⟨274, [⟨0,327⟩, ⟨327,329⟩]⟩, ⟨272, [⟨0,324⟩]⟩,
    ⟨269, [⟨0,319⟩]⟩, ⟨267, [⟨0,314⟩]⟩,
    ⟨264, [⟨0,309⟩]⟩, ⟨262, [⟨0,303⟩]⟩,
    ⟨258, [⟨0,298⟩]⟩, ⟨255, [⟨0,293⟩]⟩,
    ⟨252, [⟨0,287⟩]⟩,
    ⟨248, [⟨0,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_064 : Segment quarter 31 64 96 8833 :=
  Segment.checked 64 96 8833 [
    ⟨244, [⟨0,276⟩]⟩, ⟨240, [⟨0,270⟩]⟩,
    ⟨236, [⟨0,265⟩]⟩, ⟨231, [⟨0,259⟩]⟩,
    ⟨226, [⟨0,252⟩]⟩, ⟨221, [⟨0,246⟩]⟩,
    ⟨216, [⟨0,240⟩]⟩, ⟨210, [⟨0,233⟩]⟩,
    ⟨204, [⟨0,227⟩]⟩, ⟨198, [⟨0,220⟩]⟩,
    ⟨192, [⟨0,212⟩]⟩, ⟨185, [⟨0,205⟩]⟩,
    ⟨178, [⟨0,197⟩]⟩, ⟨171, [⟨0,189⟩]⟩,
    ⟨163, [⟨0,181⟩]⟩, ⟨155, [⟨0,172⟩]⟩,
    ⟨147, [⟨0,163⟩]⟩, ⟨138, [⟨0,153⟩]⟩,
    ⟨128, [⟨0,143⟩]⟩, ⟨117, [⟨0,131⟩]⟩,
    ⟨106, [⟨0,119⟩]⟩, ⟨93, [⟨0,105⟩]⟩,
    ⟨79, [⟨0,89⟩]⟩, ⟨61, [⟨0,69⟩]⟩,
    ⟨37, [⟨0,41⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_096 : Segment quarter 31 96 128 5848 :=
  Segment.checked 96 128 5848 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨220,268⟩]⟩, ⟨0, [⟨208,278⟩]⟩,
    ⟨0, [⟨198,285⟩]⟩, ⟨0, [⟨189,291⟩]⟩,
    ⟨0, [⟨182,296⟩]⟩, ⟨0, [⟨174,301⟩]⟩,
    ⟨0, [⟨168,305⟩]⟩, ⟨0, [⟨161,309⟩]⟩,
    ⟨0, [⟨155,312⟩]⟩, ⟨0, [⟨149,315⟩]⟩,
    ⟨0, [⟨144,318⟩]⟩, ⟨0, [⟨138,320⟩]⟩,
    ⟨0, [⟨133,322⟩]⟩, ⟨0, [⟨127,325⟩]⟩,
    ⟨0, [⟨122,327⟩]⟩, ⟨0, [⟨117,328⟩]⟩,
    ⟨0, [⟨112,330⟩]⟩, ⟨0, [⟨108,331⟩]⟩,
    ⟨0, [⟨103,333⟩]⟩, ⟨0, [⟨98,334⟩]⟩,
    ⟨0, [⟨94,335⟩]⟩, ⟨0, [⟨89,336⟩]⟩,
    ⟨0, [⟨85,337⟩]⟩, ⟨0, [⟨81,337⟩]⟩,
    ⟨0, [⟨77,338⟩]⟩, ⟨0, [⟨73,338⟩]⟩,
    ⟨0, [⟨69,339⟩]⟩, ⟨0, [⟨65,339⟩]⟩,
    ⟨0, [⟨61,339⟩]⟩,
    ⟨0, [⟨57,339⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_128 : Segment quarter 31 128 160 10272 :=
  Segment.checked 128 160 10272 [
    ⟨0, [⟨54,339⟩]⟩, ⟨0, [⟨50,338⟩]⟩,
    ⟨0, [⟨47,338⟩]⟩, ⟨0, [⟨43,337⟩]⟩,
    ⟨0, [⟨40,337⟩]⟩, ⟨0, [⟨37,336⟩]⟩,
    ⟨0, [⟨34,335⟩]⟩, ⟨0, [⟨31,334⟩]⟩,
    ⟨0, [⟨28,333⟩]⟩, ⟨0, [⟨25,332⟩]⟩,
    ⟨0, [⟨23,331⟩]⟩, ⟨0, [⟨20,329⟩]⟩,
    ⟨0, [⟨18,328⟩]⟩, ⟨0, [⟨16,326⟩]⟩,
    ⟨0, [⟨14,324⟩]⟩, ⟨0, [⟨12,322⟩]⟩,
    ⟨0, [⟨11,321⟩]⟩, ⟨0, [⟨10,319⟩]⟩,
    ⟨0, [⟨9,316⟩]⟩, ⟨0, [⟨8,314⟩]⟩,
    ⟨0, [⟨8,312⟩]⟩, ⟨0, [⟨8,309⟩]⟩,
    ⟨0, [⟨8,307⟩]⟩, ⟨38, [⟨8,304⟩]⟩,
    ⟨54, [⟨8,301⟩]⟩, ⟨66, [⟨8,298⟩]⟩,
    ⟨76, [⟨7,295⟩]⟩, ⟨85, [⟨6,292⟩]⟩,
    ⟨92, [⟨3,289⟩]⟩, ⟨99, [⟨0,285⟩]⟩,
    ⟨105, [⟨0,282⟩]⟩,
    ⟨110, [⟨0,278⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_160 : Segment quarter 31 160 192 9575 :=
  Segment.checked 160 192 9575 [
    ⟨115, [⟨0,274⟩]⟩, ⟨119, [⟨0,271⟩]⟩,
    ⟨123, [⟨0,267⟩]⟩, ⟨127, [⟨0,262⟩]⟩,
    ⟨130, [⟨0,258⟩]⟩, ⟨133, [⟨0,254⟩]⟩,
    ⟨135, [⟨0,249⟩]⟩, ⟨137, [⟨0,245⟩]⟩,
    ⟨138, [⟨0,240⟩]⟩, ⟨140, [⟨0,235⟩]⟩,
    ⟨141, [⟨0,230⟩]⟩, ⟨141, [⟨0,224⟩]⟩,
    ⟨141, [⟨0,219⟩]⟩, ⟨141, [⟨0,213⟩]⟩,
    ⟨140, [⟨0,207⟩]⟩, ⟨139, [⟨0,201⟩]⟩,
    ⟨137, [⟨0,195⟩]⟩, ⟨135, [⟨0,188⟩]⟩,
    ⟨132, [⟨0,181⟩]⟩, ⟨129, [⟨0,174⟩]⟩,
    ⟨126, [⟨0,167⟩]⟩, ⟨122, [⟨0,159⟩]⟩,
    ⟨117, [⟨0,151⟩]⟩, ⟨112, [⟨0,142⟩]⟩,
    ⟨106, [⟨0,132⟩]⟩, ⟨99, [⟨0,122⟩]⟩,
    ⟨92, [⟨0,111⟩]⟩, ⟨83, [⟨0,99⟩]⟩,
    ⟨72, [⟨0,85⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨42, [⟨0,47⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_192 : Segment quarter 31 192 224 0 :=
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
theorem segment031_224 : Segment quarter 31 224 256 0 :=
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
theorem segment031_256 : Segment quarter 31 256 288 0 :=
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
theorem segment031_288 : Segment quarter 31 288 320 4774 :=
  Segment.checked 288 320 4774 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨14, []⟩,
    ⟨37, [⟨0,36⟩]⟩, ⟨49, [⟨0,55⟩]⟩,
    ⟨58, [⟨0,69⟩]⟩, ⟨65, [⟨0,80⟩]⟩,
    ⟨71, [⟨0,90⟩]⟩, ⟨76, [⟨0,99⟩]⟩,
    ⟨80, [⟨0,107⟩]⟩, ⟨83, [⟨0,115⟩]⟩,
    ⟨85, [⟨0,122⟩]⟩, ⟨87, [⟨0,128⟩]⟩,
    ⟨87, [⟨0,135⟩]⟩, ⟨87, [⟨0,140⟩]⟩,
    ⟨87, [⟨0,146⟩]⟩, ⟨85, [⟨0,151⟩]⟩,
    ⟨83, [⟨0,156⟩]⟩, ⟨80, [⟨0,161⟩]⟩,
    ⟨77, [⟨5,165⟩]⟩, ⟨73, [⟨8,170⟩]⟩,
    ⟨68, [⟨10,174⟩]⟩, ⟨62, [⟨10,178⟩]⟩,
    ⟨55, [⟨11,182⟩]⟩, ⟨45, [⟨11,185⟩]⟩,
    ⟨32, [⟨11,189⟩]⟩,
    ⟨0, [⟨11,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_320 : Segment quarter 31 320 352 4952 :=
  Segment.checked 320 352 4952 [
    ⟨0, [⟨11,195⟩]⟩, ⟨0, [⟨11,198⟩]⟩,
    ⟨0, [⟨11,201⟩]⟩, ⟨0, [⟨11,203⟩]⟩,
    ⟨0, [⟨12,205⟩]⟩, ⟨0, [⟨14,208⟩]⟩,
    ⟨0, [⟨15,210⟩]⟩, ⟨0, [⟨17,212⟩]⟩,
    ⟨0, [⟨19,213⟩]⟩, ⟨0, [⟨22,215⟩]⟩,
    ⟨0, [⟨25,216⟩]⟩, ⟨0, [⟨28,218⟩]⟩,
    ⟨0, [⟨31,219⟩]⟩, ⟨0, [⟨34,220⟩]⟩,
    ⟨0, [⟨38,220⟩]⟩, ⟨0, [⟨42,221⟩]⟩,
    ⟨0, [⟨46,221⟩]⟩, ⟨0, [⟨50,222⟩]⟩,
    ⟨0, [⟨54,221⟩]⟩, ⟨0, [⟨59,221⟩]⟩,
    ⟨0, [⟨64,220⟩]⟩, ⟨0, [⟨69,219⟩]⟩,
    ⟨0, [⟨75,218⟩]⟩, ⟨0, [⟨80,217⟩]⟩,
    ⟨0, [⟨86,215⟩]⟩, ⟨0, [⟨93,212⟩]⟩,
    ⟨0, [⟨100,209⟩]⟩, ⟨0, [⟨107,206⟩]⟩,
    ⟨0, [⟨116,201⟩]⟩, ⟨0, [⟨126,195⟩]⟩,
    ⟨0, [⟨139,186⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_352 : Segment quarter 31 352 384 0 :=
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
theorem segment031_384 : Segment quarter 31 384 416 5720 :=
  Segment.checked 384 416 5720 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨68, [⟨0,78⟩]⟩,
    ⟨86, [⟨0,98⟩]⟩, ⟨100, [⟨0,114⟩]⟩,
    ⟨112, [⟨0,129⟩]⟩, ⟨124, [⟨0,142⟩]⟩,
    ⟨134, [⟨0,154⟩]⟩, ⟨143, [⟨0,165⟩]⟩,
    ⟨152, [⟨0,175⟩]⟩, ⟨160, [⟨0,185⟩]⟩,
    ⟨168, [⟨0,194⟩]⟩, ⟨175, [⟨0,203⟩]⟩,
    ⟨182, [⟨0,211⟩]⟩, ⟨188, [⟨0,219⟩]⟩,
    ⟨195, [⟨0,227⟩]⟩, ⟨200, [⟨0,235⟩]⟩,
    ⟨206, [⟨0,242⟩]⟩,
    ⟨211, [⟨0,249⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_416 : Segment quarter 31 416 448 18960 :=
  Segment.checked 416 448 18960 [
    ⟨216, [⟨0,256⟩]⟩, ⟨220, [⟨0,263⟩]⟩,
    ⟨225, [⟨0,270⟩]⟩, ⟨229, [⟨0,276⟩]⟩,
    ⟨233, [⟨0,283⟩]⟩, ⟨236, [⟨0,289⟩]⟩,
    ⟨240, [⟨0,295⟩]⟩, ⟨243, [⟨0,301⟩]⟩,
    ⟨245, [⟨0,307⟩]⟩, ⟨248, [⟨0,312⟩]⟩,
    ⟨250, [⟨0,318⟩]⟩, ⟨253, [⟨0,323⟩]⟩,
    ⟨255, [⟨0,329⟩]⟩, ⟨256, [⟨0,334⟩]⟩,
    ⟨258, [⟨0,339⟩]⟩, ⟨259, [⟨0,344⟩]⟩,
    ⟨260, [⟨0,349⟩]⟩, ⟨261, [⟨0,354⟩]⟩,
    ⟨261, [⟨0,359⟩]⟩, ⟨262, [⟨0,364⟩]⟩,
    ⟨262, [⟨0,368⟩]⟩, ⟨262, [⟨0,373⟩]⟩,
    ⟨261, [⟨0,377⟩]⟩, ⟨260, [⟨0,382⟩]⟩,
    ⟨259, [⟨0,386⟩]⟩, ⟨258, [⟨0,391⟩]⟩,
    ⟨257, [⟨0,395⟩]⟩, ⟨256, [⟨0,399⟩]⟩,
    ⟨254, [⟨0,403⟩]⟩, ⟨252, [⟨0,407⟩]⟩,
    ⟨250, [⟨0,411⟩]⟩,
    ⟨248, [⟨0,414⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_448 : Segment quarter 31 448 480 20635 :=
  Segment.checked 448 480 20635 [
    ⟨246, [⟨0,418⟩]⟩, ⟨243, [⟨0,422⟩]⟩,
    ⟨240, [⟨0,425⟩]⟩, ⟨237, [⟨0,429⟩]⟩,
    ⟨234, [⟨0,432⟩]⟩, ⟨231, [⟨0,436⟩]⟩,
    ⟨228, [⟨0,439⟩]⟩, ⟨224, [⟨0,442⟩]⟩,
    ⟨220, [⟨0,445⟩]⟩, ⟨216, [⟨0,448⟩]⟩,
    ⟨212, [⟨0,451⟩]⟩, ⟨208, [⟨0,454⟩]⟩,
    ⟨204, [⟨0,457⟩]⟩, ⟨199, [⟨0,460⟩]⟩,
    ⟨195, [⟨0,463⟩]⟩, ⟨190, [⟨0,465⟩]⟩,
    ⟨185, [⟨0,468⟩]⟩, ⟨180, [⟨0,470⟩]⟩,
    ⟨175, [⟨0,472⟩]⟩, ⟨170, [⟨0,475⟩]⟩,
    ⟨164, [⟨0,477⟩]⟩, ⟨159, [⟨0,479⟩]⟩,
    ⟨153, [⟨0,481⟩]⟩, ⟨147, [⟨0,483⟩]⟩,
    ⟨141, [⟨0,485⟩]⟩, ⟨135, [⟨0,487⟩]⟩,
    ⟨129, [⟨0,489⟩]⟩, ⟨123, [⟨0,491⟩]⟩,
    ⟨116, [⟨0,492⟩]⟩, ⟨110, [⟨0,494⟩]⟩,
    ⟨103, [⟨0,495⟩]⟩,
    ⟨97, [⟨0,497⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment031_480 : Segment quarter 31 480 512 16488 :=
  Segment.checked 480 512 16488 [
    ⟨90, [⟨0,498⟩]⟩, ⟨83, [⟨0,499⟩]⟩,
    ⟨76, [⟨4,500⟩]⟩, ⟨69, [⟨15,501⟩]⟩,
    ⟨61, [⟨19,502⟩]⟩, ⟨54, [⟨22,503⟩]⟩,
    ⟨46, [⟨23,504⟩]⟩, ⟨37, [⟨24,505⟩]⟩,
    ⟨28, [⟨25,506⟩]⟩, ⟨16, [⟨26,506⟩]⟩,
    ⟨0, [⟨27,507⟩]⟩, ⟨0, [⟨28,507⟩]⟩,
    ⟨0, [⟨30,508⟩]⟩, ⟨0, [⟨31,508⟩]⟩,
    ⟨0, [⟨34,508⟩]⟩, ⟨0, [⟨36,508⟩]⟩,
    ⟨0, [⟨39,508⟩]⟩, ⟨0, [⟨43,508⟩]⟩,
    ⟨0, [⟨46,508⟩]⟩, ⟨0, [⟨50,508⟩]⟩,
    ⟨11, [⟨54,507⟩]⟩, ⟨25, [⟨58,507⟩]⟩,
    ⟨34, [⟨62,506⟩]⟩, ⟨43, [⟨65,506⟩]⟩,
    ⟨51, [⟨0,14⟩, ⟨68,505⟩]⟩, ⟨59, [⟨0,26⟩, ⟨71,504⟩]⟩,
    ⟨67, [⟨0,36⟩, ⟨73,503⟩]⟩, ⟨74, [⟨0,44⟩, ⟨73,503⟩]⟩,
    ⟨81, [⟨0,53⟩, ⟨73,502⟩]⟩, ⟨88, [⟨0,66⟩, ⟨66,72⟩, ⟨72,96⟩, ⟨96,501⟩]⟩,
    ⟨95, [⟨0,72⟩, ⟨72,96⟩, ⟨96,500⟩]⟩,
    ⟨102, [⟨0,48⟩, ⟨48,96⟩, ⟨96,498⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row031 : Segment quarter 31 0 512 147336 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment031_000 segment031_032) (Segment.join segment031_064 segment031_096)) (Segment.join (Segment.join segment031_128 segment031_160) (Segment.join segment031_192 segment031_224))) (Segment.join (Segment.join (Segment.join segment031_256 segment031_288) (Segment.join segment031_320 segment031_352)) (Segment.join (Segment.join segment031_384 segment031_416) (Segment.join segment031_448 segment031_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(24:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+24
  have hk0 : 24 ≤ k := by dsimp [k]; omega
  have hk1 : k < 32 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row024,by decide⟩
    · exact ⟨_,row025,by decide⟩
    · exact ⟨_,row026,by decide⟩
    · exact ⟨_,row027,by decide⟩
    · exact ⟨_,row028,by decide⟩
    · exact ⟨_,row029,by decide⟩
    · exact ⟨_,row030,by decide⟩
    · exact ⟨_,row031,by decide⟩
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

