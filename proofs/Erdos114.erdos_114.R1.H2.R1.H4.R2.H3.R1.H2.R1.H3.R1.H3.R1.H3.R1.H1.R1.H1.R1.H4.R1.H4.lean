import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H4,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1.H4.lean (LTS 21d321a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H4.R1.H4.lean (via LTS Wiki)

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
theorem segment120_000 : Segment quarter 120 0 32 19041 :=
  Segment.checked 0 32 19041 [
    ⟨294, [⟨0,192⟩, ⟨192,288⟩, ⟨288,319⟩]⟩, ⟨294, [⟨0,288⟩, ⟨288,311⟩]⟩,
    ⟨295, [⟨0,282⟩]⟩, ⟨295, [⟨0,278⟩]⟩,
    ⟨295, [⟨0,276⟩]⟩, ⟨294, [⟨0,274⟩]⟩,
    ⟨294, [⟨0,273⟩]⟩, ⟨293, [⟨0,272⟩]⟩,
    ⟨292, [⟨0,271⟩]⟩, ⟨291, [⟨0,270⟩]⟩,
    ⟨289, [⟨0,268⟩]⟩, ⟨288, [⟨0,267⟩]⟩,
    ⟨286, [⟨0,266⟩, ⟨295,317⟩]⟩, ⟨284, [⟨0,265⟩, ⟨288,323⟩]⟩,
    ⟨282, [⟨0,264⟩, ⟨282,329⟩]⟩, ⟨280, [⟨0,264⟩, ⟨276,334⟩]⟩,
    ⟨277, [⟨0,240⟩, ⟨240,264⟩, ⟨270,338⟩]⟩, ⟨275, [⟨0,252⟩, ⟨252,264⟩, ⟨264,343⟩]⟩,
    ⟨272, [⟨0,252⟩, ⟨252,264⟩, ⟨264,347⟩]⟩, ⟨269, [⟨0,240⟩, ⟨240,252⟩, ⟨252,264⟩, ⟨264,351⟩]⟩,
    ⟨265, [⟨0,240⟩, ⟨240,252⟩, ⟨252,288⟩, ⟨288,355⟩]⟩, ⟨262, [⟨0,240⟩, ⟨240,252⟩, ⟨252,359⟩]⟩,
    ⟨258, [⟨0,240⟩, ⟨240,252⟩, ⟨252,362⟩]⟩, ⟨255, [⟨0,216⟩, ⟨216,240⟩, ⟨240,252⟩, ⟨252,366⟩]⟩,
    ⟨251, [⟨0,228⟩, ⟨228,240⟩, ⟨240,369⟩]⟩, ⟨247, [⟨0,228⟩, ⟨228,240⟩, ⟨240,373⟩]⟩,
    ⟨242, [⟨0,216⟩, ⟨216,228⟩, ⟨228,240⟩, ⟨240,376⟩]⟩, ⟨238, [⟨0,216⟩, ⟨216,222⟩, ⟨222,225⟩, ⟨225,228⟩, ⟨228,379⟩]⟩,
    ⟨233, [⟨0,215⟩, ⟨223,225⟩, ⟨225,382⟩]⟩, ⟨228, [⟨0,209⟩, ⟨223,385⟩]⟩,
    ⟨223, [⟨0,204⟩, ⟨221,388⟩]⟩,
    ⟨218, [⟨0,199⟩, ⟨218,391⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_032 : Segment quarter 120 32 64 14882 :=
  Segment.checked 32 64 14882 [
    ⟨213, [⟨0,194⟩, ⟨214,394⟩]⟩, ⟨207, [⟨0,189⟩, ⟨211,397⟩]⟩,
    ⟨201, [⟨0,184⟩, ⟨207,400⟩]⟩, ⟨195, [⟨0,179⟩, ⟨203,403⟩]⟩,
    ⟨189, [⟨0,174⟩, ⟨199,405⟩]⟩, ⟨183, [⟨0,169⟩, ⟨194,408⟩]⟩,
    ⟨176, [⟨0,164⟩, ⟨190,410⟩]⟩, ⟨170, [⟨0,159⟩, ⟨185,413⟩]⟩,
    ⟨163, [⟨0,154⟩, ⟨180,415⟩]⟩, ⟨155, [⟨0,149⟩, ⟨175,417⟩]⟩,
    ⟨148, [⟨0,143⟩, ⟨170,419⟩]⟩, ⟨140, [⟨0,137⟩, ⟨165,421⟩]⟩,
    ⟨132, [⟨0,131⟩, ⟨160,423⟩]⟩, ⟨123, [⟨0,124⟩, ⟨154,425⟩]⟩,
    ⟨114, [⟨0,116⟩, ⟨149,427⟩]⟩, ⟨105, [⟨0,108⟩, ⟨144,429⟩]⟩,
    ⟨95, [⟨0,99⟩, ⟨139,431⟩]⟩, ⟨84, [⟨0,88⟩, ⟨134,433⟩]⟩,
    ⟨72, [⟨0,76⟩, ⟨129,434⟩]⟩, ⟨58, [⟨0,61⟩, ⟨124,436⟩]⟩,
    ⟨40, [⟨0,41⟩, ⟨120,437⟩]⟩, ⟨0, [⟨115,439⟩]⟩,
    ⟨0, [⟨111,440⟩]⟩, ⟨0, [⟨106,441⟩]⟩,
    ⟨0, [⟨102,442⟩]⟩, ⟨0, [⟨98,444⟩]⟩,
    ⟨0, [⟨94,445⟩]⟩, ⟨0, [⟨90,445⟩]⟩,
    ⟨0, [⟨86,446⟩]⟩, ⟨0, [⟨82,447⟩]⟩,
    ⟨0, [⟨78,448⟩]⟩,
    ⟨0, [⟨74,448⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_064 : Segment quarter 120 64 96 13556 :=
  Segment.checked 64 96 13556 [
    ⟨0, [⟨70,449⟩]⟩, ⟨0, [⟨66,450⟩]⟩,
    ⟨0, [⟨63,450⟩]⟩, ⟨0, [⟨59,450⟩]⟩,
    ⟨0, [⟨56,451⟩]⟩, ⟨0, [⟨52,451⟩]⟩,
    ⟨0, [⟨49,451⟩]⟩, ⟨0, [⟨46,451⟩]⟩,
    ⟨0, [⟨43,451⟩]⟩, ⟨0, [⟨39,450⟩]⟩,
    ⟨0, [⟨36,450⟩]⟩, ⟨0, [⟨33,450⟩]⟩,
    ⟨0, [⟨31,449⟩]⟩, ⟨0, [⟨28,449⟩]⟩,
    ⟨0, [⟨25,448⟩]⟩, ⟨0, [⟨23,447⟩]⟩,
    ⟨0, [⟨20,446⟩]⟩, ⟨0, [⟨18,445⟩]⟩,
    ⟨0, [⟨16,444⟩]⟩, ⟨0, [⟨14,443⟩]⟩,
    ⟨0, [⟨13,442⟩]⟩, ⟨0, [⟨11,441⟩]⟩,
    ⟨0, [⟨10,440⟩]⟩, ⟨0, [⟨10,438⟩]⟩,
    ⟨0, [⟨9,437⟩]⟩, ⟨0, [⟨9,435⟩]⟩,
    ⟨0, [⟨9,434⟩]⟩, ⟨21, [⟨9,432⟩]⟩,
    ⟨43, [⟨8,430⟩]⟩, ⟨58, [⟨8,428⟩]⟩,
    ⟨70, [⟨8,426⟩]⟩,
    ⟨80, [⟨7,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_096 : Segment quarter 120 96 128 17294 :=
  Segment.checked 96 128 17294 [
    ⟨90, [⟨5,422⟩]⟩, ⟨98, [⟨0,419⟩]⟩,
    ⟨106, [⟨0,417⟩]⟩, ⟨114, [⟨0,415⟩]⟩,
    ⟨121, [⟨0,412⟩]⟩, ⟨127, [⟨0,409⟩]⟩,
    ⟨133, [⟨0,407⟩]⟩, ⟨139, [⟨0,404⟩]⟩,
    ⟨145, [⟨0,401⟩]⟩, ⟨150, [⟨0,398⟩]⟩,
    ⟨155, [⟨0,395⟩]⟩, ⟨160, [⟨0,392⟩]⟩,
    ⟨165, [⟨0,388⟩]⟩, ⟨169, [⟨0,385⟩]⟩,
    ⟨173, [⟨0,382⟩]⟩, ⟨177, [⟨0,378⟩]⟩,
    ⟨180, [⟨0,375⟩]⟩, ⟨184, [⟨0,371⟩]⟩,
    ⟨187, [⟨0,367⟩]⟩, ⟨190, [⟨0,363⟩]⟩,
    ⟨193, [⟨0,359⟩]⟩, ⟨195, [⟨0,355⟩]⟩,
    ⟨197, [⟨0,351⟩]⟩, ⟨199, [⟨0,347⟩]⟩,
    ⟨201, [⟨0,342⟩]⟩, ⟨202, [⟨0,338⟩]⟩,
    ⟨204, [⟨0,333⟩]⟩, ⟨205, [⟨0,328⟩]⟩,
    ⟨206, [⟨0,323⟩]⟩, ⟨206, [⟨0,319⟩]⟩,
    ⟨206, [⟨0,313⟩]⟩,
    ⟨206, [⟨0,308⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_128 : Segment quarter 120 128 160 10061 :=
  Segment.checked 128 160 10061 [
    ⟨206, [⟨0,303⟩]⟩, ⟨205, [⟨0,298⟩]⟩,
    ⟨204, [⟨0,292⟩]⟩, ⟨203, [⟨0,286⟩]⟩,
    ⟨202, [⟨0,280⟩]⟩, ⟨200, [⟨0,274⟩]⟩,
    ⟨198, [⟨0,268⟩]⟩, ⟨195, [⟨0,262⟩]⟩,
    ⟨193, [⟨0,256⟩]⟩, ⟨189, [⟨0,249⟩]⟩,
    ⟨186, [⟨0,242⟩]⟩, ⟨183, [⟨0,235⟩]⟩,
    ⟨179, [⟨0,228⟩]⟩, ⟨174, [⟨0,220⟩]⟩,
    ⟨169, [⟨0,212⟩]⟩, ⟨164, [⟨0,204⟩]⟩,
    ⟨159, [⟨0,195⟩]⟩, ⟨153, [⟨0,187⟩]⟩,
    ⟨146, [⟨0,177⟩]⟩, ⟨139, [⟨0,167⟩]⟩,
    ⟨131, [⟨0,157⟩]⟩, ⟨123, [⟨0,146⟩]⟩,
    ⟨113, [⟨0,134⟩]⟩, ⟨103, [⟨0,121⟩]⟩,
    ⟨91, [⟨0,106⟩]⟩, ⟨76, [⟨0,88⟩]⟩,
    ⟨58, [⟨0,67⟩]⟩, ⟨31, [⟨0,34⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_160 : Segment quarter 120 160 192 0 :=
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
theorem segment120_192 : Segment quarter 120 192 224 0 :=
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
theorem segment120_224 : Segment quarter 120 224 256 0 :=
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
theorem segment120_256 : Segment quarter 120 256 288 0 :=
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
theorem segment120_288 : Segment quarter 120 288 320 0 :=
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
theorem segment120_320 : Segment quarter 120 320 352 0 :=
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
theorem segment120_352 : Segment quarter 120 352 384 7226 :=
  Segment.checked 352 384 7226 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,34⟩]⟩, ⟨59, [⟨0,68⟩]⟩,
    ⟨77, [⟨0,89⟩]⟩, ⟨92, [⟨0,107⟩]⟩,
    ⟨104, [⟨0,122⟩]⟩, ⟨115, [⟨0,135⟩]⟩,
    ⟨125, [⟨0,148⟩]⟩, ⟨134, [⟨0,159⟩]⟩,
    ⟨142, [⟨0,169⟩]⟩, ⟨149, [⟨0,179⟩]⟩,
    ⟨156, [⟨0,189⟩]⟩, ⟨162, [⟨0,198⟩]⟩,
    ⟨168, [⟨0,206⟩]⟩, ⟨173, [⟨0,215⟩]⟩,
    ⟨178, [⟨0,223⟩]⟩, ⟨183, [⟨0,230⟩]⟩,
    ⟨187, [⟨0,238⟩]⟩, ⟨191, [⟨0,245⟩]⟩,
    ⟨195, [⟨0,252⟩]⟩, ⟨198, [⟨0,259⟩]⟩,
    ⟨201, [⟨0,265⟩]⟩,
    ⟨204, [⟨0,272⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_384 : Segment quarter 120 384 416 17687 :=
  Segment.checked 384 416 17687 [
    ⟨206, [⟨0,278⟩]⟩, ⟨209, [⟨0,284⟩]⟩,
    ⟨210, [⟨0,290⟩]⟩, ⟨212, [⟨0,296⟩]⟩,
    ⟨213, [⟨0,301⟩]⟩, ⟨214, [⟨0,307⟩]⟩,
    ⟨215, [⟨0,312⟩]⟩, ⟨216, [⟨0,317⟩]⟩,
    ⟨216, [⟨0,323⟩]⟩, ⟨216, [⟨0,328⟩]⟩,
    ⟨215, [⟨0,333⟩]⟩, ⟨215, [⟨0,337⟩]⟩,
    ⟨214, [⟨0,342⟩]⟩, ⟨213, [⟨0,347⟩]⟩,
    ⟨211, [⟨0,351⟩]⟩, ⟨210, [⟨0,356⟩]⟩,
    ⟨208, [⟨0,360⟩]⟩, ⟨206, [⟨0,364⟩]⟩,
    ⟨204, [⟨0,368⟩]⟩, ⟨201, [⟨0,372⟩]⟩,
    ⟨199, [⟨0,376⟩]⟩, ⟨196, [⟨0,380⟩]⟩,
    ⟨193, [⟨0,384⟩]⟩, ⟨189, [⟨0,388⟩]⟩,
    ⟨186, [⟨0,391⟩]⟩, ⟨182, [⟨0,395⟩]⟩,
    ⟨178, [⟨0,398⟩]⟩, ⟨174, [⟨0,401⟩]⟩,
    ⟨169, [⟨0,405⟩]⟩, ⟨165, [⟨0,408⟩]⟩,
    ⟨160, [⟨0,411⟩]⟩,
    ⟨155, [⟨0,414⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_416 : Segment quarter 120 416 448 15383 :=
  Segment.checked 416 448 15383 [
    ⟨150, [⟨0,417⟩]⟩, ⟨144, [⟨0,419⟩]⟩,
    ⟨138, [⟨0,422⟩]⟩, ⟨132, [⟨0,425⟩]⟩,
    ⟨126, [⟨0,427⟩]⟩, ⟨119, [⟨0,430⟩]⟩,
    ⟨112, [⟨0,432⟩]⟩, ⟨104, [⟨0,434⟩]⟩,
    ⟨96, [⟨0,436⟩]⟩, ⟨88, [⟨6,439⟩]⟩,
    ⟨78, [⟨7,441⟩]⟩, ⟨68, [⟨8,443⟩]⟩,
    ⟨56, [⟨9,444⟩]⟩, ⟨42, [⟨9,446⟩]⟩,
    ⟨20, [⟨9,448⟩]⟩, ⟨0, [⟨9,449⟩]⟩,
    ⟨0, [⟨9,451⟩]⟩, ⟨0, [⟨10,452⟩]⟩,
    ⟨0, [⟨10,454⟩]⟩, ⟨0, [⟨11,455⟩]⟩,
    ⟨0, [⟨12,456⟩]⟩, ⟨0, [⟨14,457⟩]⟩,
    ⟨0, [⟨15,458⟩]⟩, ⟨0, [⟨17,459⟩]⟩,
    ⟨0, [⟨19,460⟩]⟩, ⟨0, [⟨21,461⟩]⟩,
    ⟨0, [⟨24,461⟩]⟩, ⟨0, [⟨26,462⟩]⟩,
    ⟨0, [⟨29,462⟩]⟩, ⟨0, [⟨32,463⟩]⟩,
    ⟨0, [⟨35,463⟩]⟩,
    ⟨0, [⟨38,463⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_448 : Segment quarter 120 448 480 14470 :=
  Segment.checked 448 480 14470 [
    ⟨0, [⟨41,463⟩]⟩, ⟨0, [⟨44,464⟩]⟩,
    ⟨0, [⟨47,464⟩]⟩, ⟨0, [⟨51,463⟩]⟩,
    ⟨0, [⟨54,463⟩]⟩, ⟨0, [⟨58,463⟩]⟩,
    ⟨0, [⟨61,463⟩]⟩, ⟨0, [⟨65,462⟩]⟩,
    ⟨0, [⟨69,462⟩]⟩, ⟨0, [⟨73,461⟩]⟩,
    ⟨0, [⟨77,460⟩]⟩, ⟨0, [⟨81,460⟩]⟩,
    ⟨0, [⟨85,459⟩]⟩, ⟨0, [⟨89,458⟩]⟩,
    ⟨0, [⟨93,457⟩]⟩, ⟨0, [⟨98,456⟩]⟩,
    ⟨0, [⟨102,455⟩]⟩, ⟨38, [⟨0,37⟩, ⟨107,453⟩]⟩,
    ⟨55, [⟨0,57⟩, ⟨112,452⟩]⟩, ⟨69, [⟨0,71⟩, ⟨117,451⟩]⟩,
    ⟨80, [⟨0,82⟩, ⟨122,449⟩]⟩, ⟨91, [⟨0,92⟩, ⟨127,448⟩]⟩,
    ⟨101, [⟨0,100⟩, ⟨133,446⟩]⟩, ⟨110, [⟨0,108⟩, ⟨138,445⟩]⟩,
    ⟨119, [⟨0,115⟩, ⟨144,443⟩]⟩, ⟨127, [⟨0,121⟩, ⟨149,441⟩]⟩,
    ⟨135, [⟨0,127⟩, ⟨154,439⟩]⟩, ⟨143, [⟨0,133⟩, ⟨159,437⟩]⟩,
    ⟨150, [⟨0,138⟩, ⟨164,435⟩]⟩, ⟨158, [⟨0,143⟩, ⟨169,433⟩]⟩,
    ⟨164, [⟨0,149⟩, ⟨173,431⟩]⟩,
    ⟨171, [⟨0,154⟩, ⟨177,429⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment120_480 : Segment quarter 120 480 512 20117 :=
  Segment.checked 480 512 20117 [
    ⟨178, [⟨0,160⟩, ⟨180,427⟩]⟩, ⟨184, [⟨0,165⟩, ⟨183,425⟩]⟩,
    ⟨190, [⟨0,171⟩, ⟨183,192⟩, ⟨192,422⟩]⟩, ⟨196, [⟨0,179⟩, ⟨182,183⟩, ⟨183,192⟩, ⟨192,420⟩]⟩,
    ⟨202, [⟨0,180⟩, ⟨180,192⟩, ⟨192,417⟩]⟩, ⟨208, [⟨0,168⟩, ⟨168,192⟩, ⟨192,216⟩, ⟨216,415⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,216⟩, ⟨216,412⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,216⟩, ⟨216,409⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,216⟩, ⟨216,407⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,216⟩, ⟨216,404⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,216⟩, ⟨216,401⟩]⟩, ⟨238, [⟨0,216⟩, ⟨216,288⟩, ⟨288,398⟩]⟩,
    ⟨243, [⟨0,216⟩, ⟨216,240⟩, ⟨240,395⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,392⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,240⟩, ⟨240,389⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,240⟩, ⟨240,385⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,382⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,240⟩, ⟨240,379⟩]⟩,
    ⟨265, [⟨0,240⟩, ⟨240,376⟩]⟩, ⟨269, [⟨0,240⟩, ⟨240,288⟩, ⟨288,372⟩]⟩,
    ⟨272, [⟨0,240⟩, ⟨240,288⟩, ⟨288,369⟩]⟩, ⟨274, [⟨0,240⟩, ⟨240,288⟩, ⟨288,365⟩]⟩,
    ⟨277, [⟨0,240⟩, ⟨240,288⟩, ⟨288,361⟩]⟩, ⟨280, [⟨0,240⟩, ⟨240,288⟩, ⟨288,358⟩]⟩,
    ⟨282, [⟨0,240⟩, ⟨240,288⟩, ⟨288,354⟩]⟩, ⟨284, [⟨0,240⟩, ⟨240,288⟩, ⟨288,350⟩]⟩,
    ⟨286, [⟨0,240⟩, ⟨240,288⟩, ⟨288,346⟩]⟩, ⟨288, [⟨0,240⟩, ⟨240,288⟩, ⟨288,342⟩]⟩,
    ⟨289, [⟨0,192⟩, ⟨192,288⟩, ⟨288,338⟩]⟩, ⟨291, [⟨0,192⟩, ⟨192,288⟩, ⟨288,334⟩]⟩,
    ⟨292, [⟨0,192⟩, ⟨192,288⟩, ⟨288,329⟩]⟩,
    ⟨293, [⟨0,192⟩, ⟨192,288⟩, ⟨288,324⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row120 : Segment quarter 120 0 512 149717 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment120_000 segment120_032) (Segment.join segment120_064 segment120_096)) (Segment.join (Segment.join segment120_128 segment120_160) (Segment.join segment120_192 segment120_224))) (Segment.join (Segment.join (Segment.join segment120_256 segment120_288) (Segment.join segment120_320 segment120_352)) (Segment.join (Segment.join segment120_384 segment120_416) (Segment.join segment120_448 segment120_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_000 : Segment quarter 121 0 32 19085 :=
  Segment.checked 0 32 19085 [
    ⟨294, [⟨0,192⟩, ⟨192,288⟩, ⟨288,312⟩]⟩, ⟨294, [⟨0,282⟩]⟩,
    ⟨295, [⟨0,278⟩]⟩, ⟨295, [⟨0,276⟩]⟩,
    ⟨295, [⟨0,274⟩]⟩, ⟨294, [⟨0,273⟩]⟩,
    ⟨293, [⟨0,272⟩]⟩, ⟨292, [⟨0,271⟩]⟩,
    ⟨291, [⟨0,270⟩]⟩, ⟨290, [⟨0,269⟩]⟩,
    ⟨289, [⟨0,268⟩]⟩, ⟨287, [⟨0,267⟩, ⟨296,316⟩]⟩,
    ⟨285, [⟨0,266⟩, ⟨288,323⟩]⟩, ⟨283, [⟨0,266⟩, ⟨282,328⟩]⟩,
    ⟨281, [⟨0,265⟩, ⟨265,266⟩, ⟨276,333⟩]⟩, ⟨279, [⟨0,240⟩, ⟨240,264⟩, ⟨264,270⟩, ⟨270,338⟩]⟩,
    ⟨276, [⟨0,240⟩, ⟨240,264⟩, ⟨264,342⟩]⟩, ⟨273, [⟨0,252⟩, ⟨252,264⟩, ⟨264,346⟩]⟩,
    ⟨270, [⟨0,252⟩, ⟨252,264⟩, ⟨264,350⟩]⟩, ⟨267, [⟨0,240⟩, ⟨240,252⟩, ⟨252,288⟩, ⟨288,354⟩]⟩,
    ⟨264, [⟨0,240⟩, ⟨240,252⟩, ⟨252,358⟩]⟩, ⟨260, [⟨0,240⟩, ⟨240,252⟩, ⟨252,362⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,264⟩, ⟨264,365⟩]⟩, ⟨253, [⟨0,216⟩, ⟨216,240⟩, ⟨240,369⟩]⟩,
    ⟨249, [⟨0,228⟩, ⟨228,240⟩, ⟨240,372⟩]⟩, ⟨245, [⟨0,216⟩, ⟨216,228⟩, ⟨228,240⟩, ⟨240,376⟩]⟩,
    ⟨240, [⟨0,216⟩, ⟨216,228⟩, ⟨228,240⟩, ⟨240,379⟩]⟩, ⟨236, [⟨0,216⟩, ⟨216,222⟩, ⟨222,228⟩, ⟨228,382⟩]⟩,
    ⟨231, [⟨0,213⟩, ⟨220,228⟩, ⟨228,385⟩]⟩, ⟨226, [⟨0,207⟩, ⟨220,388⟩]⟩,
    ⟨221, [⟨0,202⟩, ⟨218,391⟩]⟩,
    ⟨216, [⟨0,196⟩, ⟨215,394⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_032 : Segment quarter 121 32 64 14870 :=
  Segment.checked 32 64 14870 [
    ⟨210, [⟨0,191⟩, ⟨212,397⟩]⟩, ⟨205, [⟨0,186⟩, ⟨208,400⟩]⟩,
    ⟨199, [⟨0,181⟩, ⟨204,402⟩]⟩, ⟨193, [⟨0,177⟩, ⟨200,405⟩]⟩,
    ⟨186, [⟨0,172⟩, ⟨196,408⟩]⟩, ⟨180, [⟨0,167⟩, ⟨192,410⟩]⟩,
    ⟨173, [⟨0,162⟩, ⟨187,412⟩]⟩, ⟨166, [⟨0,156⟩, ⟨182,415⟩]⟩,
    ⟨159, [⟨0,151⟩, ⟨177,417⟩]⟩, ⟨152, [⟨0,146⟩, ⟨172,419⟩]⟩,
    ⟨144, [⟨0,140⟩, ⟨167,421⟩]⟩, ⟨136, [⟨0,134⟩, ⟨162,424⟩]⟩,
    ⟨128, [⟨0,127⟩, ⟨157,426⟩]⟩, ⟨120, [⟨0,120⟩, ⟨151,427⟩]⟩,
    ⟨110, [⟨0,113⟩, ⟨146,429⟩]⟩, ⟨101, [⟨0,104⟩, ⟨141,431⟩]⟩,
    ⟨90, [⟨0,94⟩, ⟨136,433⟩]⟩, ⟨79, [⟨0,83⟩, ⟨131,435⟩]⟩,
    ⟨66, [⟨0,70⟩, ⟨126,436⟩]⟩, ⟨51, [⟨0,54⟩, ⟨122,438⟩]⟩,
    ⟨30, [⟨0,29⟩, ⟨117,439⟩]⟩, ⟨0, [⟨112,440⟩]⟩,
    ⟨0, [⟨108,442⟩]⟩, ⟨0, [⟨104,443⟩]⟩,
    ⟨0, [⟨99,444⟩]⟩, ⟨0, [⟨95,445⟩]⟩,
    ⟨0, [⟨91,446⟩]⟩, ⟨0, [⟨87,447⟩]⟩,
    ⟨0, [⟨83,448⟩]⟩, ⟨0, [⟨79,448⟩]⟩,
    ⟨0, [⟨75,449⟩]⟩,
    ⟨0, [⟨72,450⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_064 : Segment quarter 121 64 96 13660 :=
  Segment.checked 64 96 13660 [
    ⟨0, [⟨68,450⟩]⟩, ⟨0, [⟨64,451⟩]⟩,
    ⟨0, [⟨61,451⟩]⟩, ⟨0, [⟨57,451⟩]⟩,
    ⟨0, [⟨54,452⟩]⟩, ⟨0, [⟨50,452⟩]⟩,
    ⟨0, [⟨47,452⟩]⟩, ⟨0, [⟨44,452⟩]⟩,
    ⟨0, [⟨41,451⟩]⟩, ⟨0, [⟨37,451⟩]⟩,
    ⟨0, [⟨34,451⟩]⟩, ⟨0, [⟨32,450⟩]⟩,
    ⟨0, [⟨29,450⟩]⟩, ⟨0, [⟨26,449⟩]⟩,
    ⟨0, [⟨24,448⟩]⟩, ⟨0, [⟨21,448⟩]⟩,
    ⟨0, [⟨19,447⟩]⟩, ⟨0, [⟨17,446⟩]⟩,
    ⟨0, [⟨15,445⟩]⟩, ⟨0, [⟨13,444⟩]⟩,
    ⟨0, [⟨12,443⟩]⟩, ⟨0, [⟨11,441⟩]⟩,
    ⟨0, [⟨10,440⟩]⟩, ⟨0, [⟨9,438⟩]⟩,
    ⟨0, [⟨9,437⟩]⟩, ⟨0, [⟨9,435⟩]⟩,
    ⟨0, [⟨9,434⟩]⟩, ⟨37, [⟨9,432⟩]⟩,
    ⟨54, [⟨8,430⟩]⟩, ⟨66, [⟨8,428⟩]⟩,
    ⟨77, [⟨7,426⟩]⟩,
    ⟨87, [⟨6,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_096 : Segment quarter 121 96 128 17350 :=
  Segment.checked 96 128 17350 [
    ⟨95, [⟨2,421⟩]⟩, ⟨104, [⟨0,419⟩]⟩,
    ⟨111, [⟨0,417⟩]⟩, ⟨118, [⟨0,414⟩]⟩,
    ⟨125, [⟨0,412⟩]⟩, ⟨131, [⟨0,409⟩]⟩,
    ⟨137, [⟨0,406⟩]⟩, ⟨143, [⟨0,403⟩]⟩,
    ⟨149, [⟨0,400⟩]⟩, ⟨154, [⟨0,397⟩]⟩,
    ⟨159, [⟨0,394⟩]⟩, ⟨163, [⟨0,391⟩]⟩,
    ⟨168, [⟨0,388⟩]⟩, ⟨172, [⟨0,384⟩]⟩,
    ⟨176, [⟨0,381⟩]⟩, ⟨179, [⟨0,377⟩]⟩,
    ⟨183, [⟨0,373⟩]⟩, ⟨186, [⟨0,370⟩]⟩,
    ⟨189, [⟨0,366⟩]⟩, ⟨192, [⟨0,362⟩]⟩,
    ⟨194, [⟨0,358⟩]⟩, ⟨197, [⟨0,354⟩]⟩,
    ⟨199, [⟨0,349⟩]⟩, ⟨201, [⟨0,345⟩]⟩,
    ⟨202, [⟨0,341⟩]⟩, ⟨204, [⟨0,336⟩]⟩,
    ⟨205, [⟨0,331⟩]⟩, ⟨206, [⟨0,327⟩]⟩,
    ⟨207, [⟨0,322⟩]⟩, ⟨207, [⟨0,317⟩]⟩,
    ⟨207, [⟨0,312⟩]⟩,
    ⟨207, [⟨0,306⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_128 : Segment quarter 121 128 160 9839 :=
  Segment.checked 128 160 9839 [
    ⟨206, [⟨0,301⟩]⟩, ⟨206, [⟨0,296⟩]⟩,
    ⟨205, [⟨0,290⟩]⟩, ⟨203, [⟨0,284⟩]⟩,
    ⟨201, [⟨0,278⟩]⟩, ⟨199, [⟨0,272⟩]⟩,
    ⟨197, [⟨0,266⟩]⟩, ⟨195, [⟨0,260⟩]⟩,
    ⟨192, [⟨0,253⟩]⟩, ⟨189, [⟨0,246⟩]⟩,
    ⟨185, [⟨0,239⟩]⟩, ⟨181, [⟨0,232⟩]⟩,
    ⟨177, [⟨0,225⟩]⟩, ⟨173, [⟨0,217⟩]⟩,
    ⟨168, [⟨0,209⟩]⟩, ⟨162, [⟨0,201⟩]⟩,
    ⟨157, [⟨0,192⟩]⟩, ⟨150, [⟨0,183⟩]⟩,
    ⟨144, [⟨0,174⟩]⟩, ⟨136, [⟨0,164⟩]⟩,
    ⟨128, [⟨0,153⟩]⟩, ⟨119, [⟨0,141⟩]⟩,
    ⟨109, [⟨0,129⟩]⟩, ⟨98, [⟨0,115⟩]⟩,
    ⟨85, [⟨0,99⟩]⟩, ⟨70, [⟨0,80⟩]⟩,
    ⟨49, [⟨0,56⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_160 : Segment quarter 121 160 192 0 :=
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
theorem segment121_192 : Segment quarter 121 192 224 0 :=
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
theorem segment121_224 : Segment quarter 121 224 256 0 :=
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
theorem segment121_256 : Segment quarter 121 256 288 0 :=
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
theorem segment121_288 : Segment quarter 121 288 320 0 :=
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
theorem segment121_320 : Segment quarter 121 320 352 0 :=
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
theorem segment121_352 : Segment quarter 121 352 384 7393 :=
  Segment.checked 352 384 7393 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨44, [⟨0,50⟩]⟩, ⟨67, [⟨0,77⟩]⟩,
    ⟨83, [⟨0,97⟩]⟩, ⟨97, [⟨0,113⟩]⟩,
    ⟨109, [⟨0,127⟩]⟩, ⟨119, [⟨0,140⟩]⟩,
    ⟨128, [⟨0,152⟩]⟩, ⟨137, [⟨0,163⟩]⟩,
    ⟨145, [⟨0,173⟩]⟩, ⟨152, [⟨0,183⟩]⟩,
    ⟨158, [⟨0,192⟩]⟩, ⟨164, [⟨0,201⟩]⟩,
    ⟨170, [⟨0,210⟩]⟩, ⟨175, [⟨0,218⟩]⟩,
    ⟨180, [⟨0,225⟩]⟩, ⟨185, [⟨0,233⟩]⟩,
    ⟨189, [⟨0,240⟩]⟩, ⟨192, [⟨0,247⟩]⟩,
    ⟨196, [⟨0,254⟩]⟩, ⟨199, [⟨0,261⟩]⟩,
    ⟨202, [⟨0,267⟩]⟩,
    ⟨205, [⟨0,274⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_384 : Segment quarter 121 384 416 17681 :=
  Segment.checked 384 416 17681 [
    ⟨207, [⟨0,280⟩]⟩, ⟨209, [⟨0,286⟩]⟩,
    ⟨211, [⟨0,292⟩]⟩, ⟨212, [⟨0,298⟩]⟩,
    ⟨213, [⟨0,303⟩]⟩, ⟨214, [⟨0,309⟩]⟩,
    ⟨215, [⟨0,314⟩]⟩, ⟨215, [⟨0,319⟩]⟩,
    ⟨215, [⟨0,324⟩]⟩, ⟨215, [⟨0,329⟩]⟩,
    ⟨214, [⟨0,334⟩]⟩, ⟨214, [⟨0,339⟩]⟩,
    ⟨213, [⟨0,344⟩]⟩, ⟨211, [⟨0,348⟩]⟩,
    ⟨210, [⟨0,353⟩]⟩, ⟨208, [⟨0,357⟩]⟩,
    ⟨206, [⟨0,361⟩]⟩, ⟨204, [⟨0,366⟩]⟩,
    ⟨202, [⟨0,370⟩]⟩, ⟨199, [⟨0,374⟩]⟩,
    ⟨197, [⟨0,378⟩]⟩, ⟨194, [⟨0,381⟩]⟩,
    ⟨190, [⟨0,385⟩]⟩, ⟨187, [⟨0,389⟩]⟩,
    ⟨183, [⟨0,392⟩]⟩, ⟨179, [⟨0,396⟩]⟩,
    ⟨175, [⟨0,399⟩]⟩, ⟨171, [⟨0,402⟩]⟩,
    ⟨166, [⟨0,405⟩]⟩, ⟨162, [⟨0,409⟩]⟩,
    ⟨157, [⟨0,412⟩]⟩,
    ⟨151, [⟨0,414⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_416 : Segment quarter 121 416 448 15252 :=
  Segment.checked 416 448 15252 [
    ⟨146, [⟨0,417⟩]⟩, ⟨140, [⟨0,420⟩]⟩,
    ⟨134, [⟨0,423⟩]⟩, ⟨128, [⟨0,425⟩]⟩,
    ⟨121, [⟨0,428⟩]⟩, ⟨114, [⟨0,430⟩]⟩,
    ⟨107, [⟨0,432⟩]⟩, ⟨99, [⟨0,435⟩]⟩,
    ⟨91, [⟨5,437⟩]⟩, ⟨82, [⟨7,439⟩]⟩,
    ⟨72, [⟨8,441⟩]⟩, ⟨61, [⟨9,443⟩]⟩,
    ⟨47, [⟨9,445⟩]⟩, ⟨29, [⟨9,446⟩]⟩,
    ⟨0, [⟨9,448⟩]⟩, ⟨0, [⟨9,449⟩]⟩,
    ⟨0, [⟨10,451⟩]⟩, ⟨0, [⟨10,452⟩]⟩,
    ⟨0, [⟨11,454⟩]⟩, ⟨0, [⟨12,455⟩]⟩,
    ⟨0, [⟨13,456⟩]⟩, ⟨0, [⟨15,457⟩]⟩,
    ⟨0, [⟨16,458⟩]⟩, ⟨0, [⟨18,459⟩]⟩,
    ⟨0, [⟨21,459⟩]⟩, ⟨0, [⟨23,460⟩]⟩,
    ⟨0, [⟨25,461⟩]⟩, ⟨0, [⟨28,461⟩]⟩,
    ⟨0, [⟨31,462⟩]⟩, ⟨0, [⟨34,462⟩]⟩,
    ⟨0, [⟨37,462⟩]⟩,
    ⟨0, [⟨40,463⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_448 : Segment quarter 121 448 480 14505 :=
  Segment.checked 448 480 14505 [
    ⟨0, [⟨43,463⟩]⟩, ⟨0, [⟨46,463⟩]⟩,
    ⟨0, [⟨50,463⟩]⟩, ⟨0, [⟨53,463⟩]⟩,
    ⟨0, [⟨56,462⟩]⟩, ⟨0, [⟨60,462⟩]⟩,
    ⟨0, [⟨64,461⟩]⟩, ⟨0, [⟨67,461⟩]⟩,
    ⟨0, [⟨71,460⟩]⟩, ⟨0, [⟨75,460⟩]⟩,
    ⟨0, [⟨79,459⟩]⟩, ⟨0, [⟨83,458⟩]⟩,
    ⟨0, [⟨87,457⟩]⟩, ⟨0, [⟨92,456⟩]⟩,
    ⟨0, [⟨96,455⟩]⟩, ⟨0, [⟨101,454⟩]⟩,
    ⟨23, [⟨0,17⟩, ⟨105,453⟩]⟩, ⟨46, [⟨0,46⟩, ⟨110,452⟩]⟩,
    ⟨61, [⟨0,63⟩, ⟨115,451⟩]⟩, ⟨74, [⟨0,76⟩, ⟨120,449⟩]⟩,
    ⟨85, [⟨0,87⟩, ⟨125,448⟩]⟩, ⟨95, [⟨0,96⟩, ⟨130,446⟩]⟩,
    ⟨105, [⟨0,104⟩, ⟨136,445⟩]⟩, ⟨114, [⟨0,111⟩, ⟨141,443⟩]⟩,
    ⟨122, [⟨0,118⟩, ⟨146,441⟩]⟩, ⟨131, [⟨0,124⟩, ⟨152,439⟩]⟩,
    ⟨139, [⟨0,130⟩, ⟨157,437⟩]⟩, ⟨146, [⟨0,135⟩, ⟨162,436⟩]⟩,
    ⟨154, [⟨0,141⟩, ⟨167,434⟩]⟩, ⟨161, [⟨0,146⟩, ⟨171,431⟩]⟩,
    ⟨168, [⟨0,152⟩, ⟨175,429⟩]⟩,
    ⟨174, [⟨0,157⟩, ⟨179,427⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment121_480 : Segment quarter 121 480 512 20080 :=
  Segment.checked 480 512 20080 [
    ⟨181, [⟨0,162⟩, ⟨183,425⟩]⟩, ⟨187, [⟨0,168⟩, ⟨186,422⟩]⟩,
    ⟨193, [⟨0,174⟩, ⟨186,420⟩]⟩, ⟨199, [⟨0,183⟩, ⟨183,186⟩, ⟨186,192⟩, ⟨192,418⟩]⟩,
    ⟨205, [⟨0,180⟩, ⟨180,192⟩, ⟨192,216⟩, ⟨216,415⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,216⟩, ⟨216,412⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,216⟩, ⟨216,410⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,216⟩, ⟨216,407⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,216⟩, ⟨216,404⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,216⟩, ⟨216,401⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,216⟩, ⟨216,288⟩, ⟨288,398⟩]⟩, ⟨240, [⟨0,216⟩, ⟨216,240⟩, ⟨240,395⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,240⟩, ⟨240,392⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,240⟩, ⟨240,389⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,240⟩, ⟨240,386⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,383⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,380⟩]⟩, ⟨264, [⟨0,240⟩, ⟨240,376⟩]⟩,
    ⟨267, [⟨0,240⟩, ⟨240,288⟩, ⟨288,373⟩]⟩, ⟨270, [⟨0,240⟩, ⟨240,288⟩, ⟨288,369⟩]⟩,
    ⟨273, [⟨0,240⟩, ⟨240,288⟩, ⟨288,366⟩]⟩, ⟨276, [⟨0,240⟩, ⟨240,288⟩, ⟨288,362⟩]⟩,
    ⟨278, [⟨0,240⟩, ⟨240,288⟩, ⟨288,358⟩]⟩, ⟨281, [⟨0,240⟩, ⟨240,288⟩, ⟨288,355⟩]⟩,
    ⟨283, [⟨0,240⟩, ⟨240,288⟩, ⟨288,351⟩]⟩, ⟨285, [⟨0,240⟩, ⟨240,288⟩, ⟨288,347⟩]⟩,
    ⟨287, [⟨0,240⟩, ⟨240,288⟩, ⟨288,343⟩]⟩, ⟨288, [⟨0,192⟩, ⟨192,288⟩, ⟨288,339⟩]⟩,
    ⟨290, [⟨0,192⟩, ⟨192,288⟩, ⟨288,334⟩]⟩, ⟨291, [⟨0,192⟩, ⟨192,288⟩, ⟨288,330⟩]⟩,
    ⟨292, [⟨0,192⟩, ⟨192,288⟩, ⟨288,325⟩]⟩,
    ⟨293, [⟨0,192⟩, ⟨192,288⟩, ⟨288,319⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row121 : Segment quarter 121 0 512 149715 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment121_000 segment121_032) (Segment.join segment121_064 segment121_096)) (Segment.join (Segment.join segment121_128 segment121_160) (Segment.join segment121_192 segment121_224))) (Segment.join (Segment.join (Segment.join segment121_256 segment121_288) (Segment.join segment121_320 segment121_352)) (Segment.join (Segment.join segment121_384 segment121_416) (Segment.join segment121_448 segment121_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_000 : Segment quarter 122 0 32 19144 :=
  Segment.checked 0 32 19144 [
    ⟨294, [⟨0,281⟩]⟩, ⟨295, [⟨0,277⟩]⟩,
    ⟨295, [⟨0,276⟩]⟩, ⟨295, [⟨0,274⟩]⟩,
    ⟨294, [⟨0,273⟩]⟩, ⟨294, [⟨0,272⟩]⟩,
    ⟨293, [⟨0,272⟩]⟩, ⟨292, [⟨0,271⟩]⟩,
    ⟨291, [⟨0,270⟩]⟩, ⟨289, [⟨0,269⟩]⟩,
    ⟨288, [⟨0,269⟩, ⟨297,315⟩]⟩, ⟨286, [⟨0,268⟩, ⟨289,322⟩]⟩,
    ⟨284, [⟨0,268⟩, ⟨282,328⟩]⟩, ⟨282, [⟨0,267⟩, ⟨267,269⟩, ⟨274,333⟩]⟩,
    ⟨280, [⟨0,240⟩, ⟨240,264⟩, ⟨264,276⟩, ⟨276,338⟩]⟩, ⟨277, [⟨0,240⟩, ⟨240,264⟩, ⟨264,288⟩, ⟨288,342⟩]⟩,
    ⟨275, [⟨0,240⟩, ⟨240,264⟩, ⟨264,346⟩]⟩, ⟨272, [⟨0,240⟩, ⟨240,264⟩, ⟨264,350⟩]⟩,
    ⟨269, [⟨0,240⟩, ⟨240,264⟩, ⟨264,354⟩]⟩, ⟨266, [⟨0,240⟩, ⟨240,264⟩, ⟨264,358⟩]⟩,
    ⟨262, [⟨0,240⟩, ⟨240,264⟩, ⟨264,361⟩]⟩, ⟨259, [⟨0,240⟩, ⟨240,264⟩, ⟨264,365⟩]⟩,
    ⟨255, [⟨0,216⟩, ⟨216,240⟩, ⟨240,288⟩, ⟨288,368⟩]⟩, ⟨251, [⟨0,216⟩, ⟨216,240⟩, ⟨240,372⟩]⟩,
    ⟨247, [⟨0,228⟩, ⟨228,240⟩, ⟨240,375⟩]⟩, ⟨243, [⟨0,216⟩, ⟨216,228⟩, ⟨228,240⟩, ⟨240,378⟩]⟩,
    ⟨238, [⟨0,216⟩, ⟨216,228⟩, ⟨228,382⟩]⟩, ⟨234, [⟨0,216⟩, ⟨216,222⟩, ⟨222,240⟩, ⟨240,385⟩]⟩,
    ⟨229, [⟨0,210⟩, ⟨210,213⟩, ⟨217,222⟩, ⟨222,388⟩]⟩, ⟨224, [⟨0,205⟩, ⟨217,391⟩]⟩,
    ⟨219, [⟨0,199⟩, ⟨215,394⟩]⟩,
    ⟨213, [⟨0,194⟩, ⟨212,397⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_032 : Segment quarter 122 32 64 14828 :=
  Segment.checked 32 64 14828 [
    ⟨208, [⟨0,189⟩, ⟨209,399⟩]⟩, ⟨202, [⟨0,184⟩, ⟨205,402⟩]⟩,
    ⟨196, [⟨0,179⟩, ⟨202,405⟩]⟩, ⟨190, [⟨0,174⟩, ⟨198,407⟩]⟩,
    ⟨184, [⟨0,169⟩, ⟨193,410⟩]⟩, ⟨177, [⟨0,164⟩, ⟨189,412⟩]⟩,
    ⟨170, [⟨0,159⟩, ⟨184,415⟩]⟩, ⟨163, [⟨0,154⟩, ⟨180,417⟩]⟩,
    ⟨156, [⟨0,148⟩, ⟨175,419⟩]⟩, ⟨149, [⟨0,143⟩, ⟨170,421⟩]⟩,
    ⟨141, [⟨0,137⟩, ⟨164,424⟩]⟩, ⟨133, [⟨0,131⟩, ⟨159,426⟩]⟩,
    ⟨124, [⟨0,124⟩, ⟨154,428⟩]⟩, ⟨116, [⟨0,117⟩, ⟨149,429⟩]⟩,
    ⟨106, [⟨0,109⟩, ⟨143,431⟩]⟩, ⟨97, [⟨0,100⟩, ⟨138,433⟩]⟩,
    ⟨86, [⟨0,90⟩, ⟨133,435⟩]⟩, ⟨74, [⟨0,78⟩, ⟨128,436⟩]⟩,
    ⟨61, [⟨0,64⟩, ⟨123,438⟩]⟩, ⟨44, [⟨0,45⟩, ⟨119,439⟩]⟩,
    ⟨17, [⟨0,3⟩, ⟨114,441⟩]⟩, ⟨0, [⟨110,442⟩]⟩,
    ⟨0, [⟨105,443⟩]⟩, ⟨0, [⟨101,444⟩]⟩,
    ⟨0, [⟨97,445⟩]⟩, ⟨0, [⟨93,446⟩]⟩,
    ⟨0, [⟨89,447⟩]⟩, ⟨0, [⟨85,448⟩]⟩,
    ⟨0, [⟨81,449⟩]⟩, ⟨0, [⟨77,450⟩]⟩,
    ⟨0, [⟨73,450⟩]⟩,
    ⟨0, [⟨69,451⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_064 : Segment quarter 122 64 96 13779 :=
  Segment.checked 64 96 13779 [
    ⟨0, [⟨66,451⟩]⟩, ⟨0, [⟨62,452⟩]⟩,
    ⟨0, [⟨58,452⟩]⟩, ⟨0, [⟨55,452⟩]⟩,
    ⟨0, [⟨51,452⟩]⟩, ⟨0, [⟨48,453⟩]⟩,
    ⟨0, [⟨45,452⟩]⟩, ⟨0, [⟨42,452⟩]⟩,
    ⟨0, [⟨39,452⟩]⟩, ⟨0, [⟨36,452⟩]⟩,
    ⟨0, [⟨33,451⟩]⟩, ⟨0, [⟨30,451⟩]⟩,
    ⟨0, [⟨27,450⟩]⟩, ⟨0, [⟨25,450⟩]⟩,
    ⟨0, [⟨22,449⟩]⟩, ⟨0, [⟨20,448⟩]⟩,
    ⟨0, [⟨18,447⟩]⟩, ⟨0, [⟨16,446⟩]⟩,
    ⟨0, [⟨14,445⟩]⟩, ⟨0, [⟨12,444⟩]⟩,
    ⟨0, [⟨11,443⟩]⟩, ⟨0, [⟨10,441⟩]⟩,
    ⟨0, [⟨9,440⟩]⟩, ⟨0, [⟨9,439⟩]⟩,
    ⟨0, [⟨9,437⟩]⟩, ⟨0, [⟨9,435⟩]⟩,
    ⟨30, [⟨9,433⟩]⟩, ⟨49, [⟨8,432⟩]⟩,
    ⟨62, [⟨8,430⟩]⟩, ⟨73, [⟨8,428⟩]⟩,
    ⟨83, [⟨6,426⟩]⟩,
    ⟨93, [⟨4,423⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_096 : Segment quarter 122 96 128 17401 :=
  Segment.checked 96 128 17401 [
    ⟨101, [⟨0,421⟩]⟩, ⟨109, [⟨0,419⟩]⟩,
    ⟨116, [⟨0,416⟩]⟩, ⟨123, [⟨0,414⟩]⟩,
    ⟨129, [⟨0,411⟩]⟩, ⟨135, [⟨0,408⟩]⟩,
    ⟨141, [⟨0,405⟩]⟩, ⟨147, [⟨0,403⟩]⟩,
    ⟨152, [⟨0,400⟩]⟩, ⟨157, [⟨0,396⟩]⟩,
    ⟨162, [⟨0,393⟩]⟩, ⟨166, [⟨0,390⟩]⟩,
    ⟨171, [⟨0,387⟩]⟩, ⟨175, [⟨0,383⟩]⟩,
    ⟨178, [⟨0,380⟩]⟩, ⟨182, [⟨0,376⟩]⟩,
    ⟨185, [⟨0,372⟩]⟩, ⟨188, [⟨0,369⟩]⟩,
    ⟨191, [⟨0,365⟩]⟩, ⟨194, [⟨0,361⟩]⟩,
    ⟨196, [⟨0,357⟩]⟩, ⟨199, [⟨0,352⟩]⟩,
    ⟨201, [⟨0,348⟩]⟩, ⟨202, [⟨0,344⟩]⟩,
    ⟨204, [⟨0,339⟩]⟩, ⟨205, [⟨0,335⟩]⟩,
    ⟨206, [⟨0,330⟩]⟩, ⟨207, [⟨0,325⟩]⟩,
    ⟨207, [⟨0,320⟩]⟩, ⟨208, [⟨0,315⟩]⟩,
    ⟨208, [⟨0,310⟩]⟩,
    ⟨207, [⟨0,305⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_128 : Segment quarter 122 128 160 9676 :=
  Segment.checked 128 160 9676 [
    ⟨207, [⟨0,299⟩]⟩, ⟨206, [⟨0,294⟩]⟩,
    ⟨205, [⟨0,288⟩]⟩, ⟨203, [⟨0,282⟩]⟩,
    ⟨201, [⟨0,276⟩]⟩, ⟨199, [⟨0,270⟩]⟩,
    ⟨197, [⟨0,264⟩]⟩, ⟨194, [⟨0,257⟩]⟩,
    ⟨191, [⟨0,251⟩]⟩, ⟨188, [⟨0,244⟩]⟩,
    ⟨184, [⟨0,237⟩]⟩, ⟨180, [⟨0,229⟩]⟩,
    ⟨176, [⟨0,222⟩]⟩, ⟨171, [⟨0,214⟩]⟩,
    ⟨166, [⟨0,206⟩]⟩, ⟨160, [⟨0,198⟩]⟩,
    ⟨154, [⟨0,189⟩]⟩, ⟨148, [⟨0,180⟩]⟩,
    ⟨141, [⟨0,170⟩]⟩, ⟨133, [⟨0,159⟩]⟩,
    ⟨125, [⟨0,148⟩]⟩, ⟨116, [⟨0,137⟩]⟩,
    ⟨105, [⟨0,124⟩]⟩, ⟨93, [⟨0,109⟩]⟩,
    ⟨80, [⟨0,92⟩]⟩, ⟨62, [⟨0,72⟩]⟩,
    ⟨38, [⟨0,42⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_160 : Segment quarter 122 160 192 0 :=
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
theorem segment122_192 : Segment quarter 122 192 224 0 :=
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
theorem segment122_224 : Segment quarter 122 224 256 0 :=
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
theorem segment122_256 : Segment quarter 122 256 288 0 :=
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
theorem segment122_288 : Segment quarter 122 288 320 0 :=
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
theorem segment122_320 : Segment quarter 122 320 352 0 :=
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
theorem segment122_352 : Segment quarter 122 352 384 7597 :=
  Segment.checked 352 384 7597 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨21, [⟨0,22⟩]⟩,
    ⟨55, [⟨0,62⟩]⟩, ⟨74, [⟨0,85⟩]⟩,
    ⟨89, [⟨0,104⟩]⟩, ⟨102, [⟨0,119⟩]⟩,
    ⟨113, [⟨0,133⟩]⟩, ⟨123, [⟨0,145⟩]⟩,
    ⟨132, [⟨0,156⟩]⟩, ⟨140, [⟨0,167⟩]⟩,
    ⟨147, [⟨0,177⟩]⟩, ⟨154, [⟨0,187⟩]⟩,
    ⟨161, [⟨0,196⟩]⟩, ⟨166, [⟨0,204⟩]⟩,
    ⟨172, [⟨0,213⟩]⟩, ⟨177, [⟨0,221⟩]⟩,
    ⟨182, [⟨0,228⟩]⟩, ⟨186, [⟨0,236⟩]⟩,
    ⟨190, [⟨0,243⟩]⟩, ⟨194, [⟨0,250⟩]⟩,
    ⟨197, [⟨0,257⟩]⟩, ⟨200, [⟨0,263⟩]⟩,
    ⟨203, [⟨0,270⟩]⟩,
    ⟨205, [⟨0,276⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_384 : Segment quarter 122 384 416 17675 :=
  Segment.checked 384 416 17675 [
    ⟨207, [⟨0,282⟩]⟩, ⟨209, [⟨0,288⟩]⟩,
    ⟨211, [⟨0,294⟩]⟩, ⟨212, [⟨0,300⟩]⟩,
    ⟨213, [⟨0,305⟩]⟩, ⟨214, [⟨0,311⟩]⟩,
    ⟨214, [⟨0,316⟩]⟩, ⟨215, [⟨0,321⟩]⟩,
    ⟨215, [⟨0,326⟩]⟩, ⟨214, [⟨0,331⟩]⟩,
    ⟨213, [⟨0,336⟩]⟩, ⟨213, [⟨0,341⟩]⟩,
    ⟨211, [⟨0,345⟩]⟩, ⟨210, [⟨0,350⟩]⟩,
    ⟨208, [⟨0,354⟩]⟩, ⟨207, [⟨0,359⟩]⟩,
    ⟨205, [⟨0,363⟩]⟩, ⟨202, [⟨0,367⟩]⟩,
    ⟨200, [⟨0,371⟩]⟩, ⟨197, [⟨0,375⟩]⟩,
    ⟨194, [⟨0,379⟩]⟩, ⟨191, [⟨0,383⟩]⟩,
    ⟨188, [⟨0,386⟩]⟩, ⟨184, [⟨0,390⟩]⟩,
    ⟨181, [⟨0,393⟩]⟩, ⟨177, [⟨0,397⟩]⟩,
    ⟨172, [⟨0,400⟩]⟩, ⟨168, [⟨0,403⟩]⟩,
    ⟨163, [⟨0,406⟩]⟩, ⟨158, [⟨0,409⟩]⟩,
    ⟨153, [⟨0,412⟩]⟩,
    ⟨148, [⟨0,415⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_416 : Segment quarter 122 416 448 15122 :=
  Segment.checked 416 448 15122 [
    ⟨142, [⟨0,418⟩]⟩, ⟨136, [⟨0,421⟩]⟩,
    ⟨130, [⟨0,423⟩]⟩, ⟨124, [⟨0,426⟩]⟩,
    ⟨117, [⟨0,428⟩]⟩, ⟨110, [⟨0,431⟩]⟩,
    ⟨102, [⟨0,433⟩]⟩, ⟨94, [⟨3,435⟩]⟩,
    ⟨85, [⟨6,437⟩]⟩, ⟨75, [⟨8,439⟩]⟩,
    ⟨65, [⟨8,441⟩]⟩, ⟨52, [⟨9,443⟩]⟩,
    ⟨36, [⟨9,445⟩]⟩, ⟨0, [⟨9,446⟩]⟩,
    ⟨0, [⟨9,448⟩]⟩, ⟨0, [⟨9,449⟩]⟩,
    ⟨0, [⟨10,451⟩]⟩, ⟨0, [⟨10,452⟩]⟩,
    ⟨0, [⟨11,453⟩]⟩, ⟨0, [⟨12,455⟩]⟩,
    ⟨0, [⟨14,456⟩]⟩, ⟨0, [⟨16,457⟩]⟩,
    ⟨0, [⟨18,457⟩]⟩, ⟨0, [⟨20,458⟩]⟩,
    ⟨0, [⟨22,459⟩]⟩, ⟨0, [⟨24,460⟩]⟩,
    ⟨0, [⟨27,460⟩]⟩, ⟨0, [⟨30,461⟩]⟩,
    ⟨0, [⟨33,461⟩]⟩, ⟨0, [⟨36,461⟩]⟩,
    ⟨0, [⟨39,462⟩]⟩,
    ⟨0, [⟨42,462⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_448 : Segment quarter 122 448 480 14521 :=
  Segment.checked 448 480 14521 [
    ⟨0, [⟨45,462⟩]⟩, ⟨0, [⟨48,462⟩]⟩,
    ⟨0, [⟨52,462⟩]⟩, ⟨0, [⟨55,462⟩]⟩,
    ⟨0, [⟨59,461⟩]⟩, ⟨0, [⟨62,461⟩]⟩,
    ⟨0, [⟨66,460⟩]⟩, ⟨0, [⟨70,460⟩]⟩,
    ⟨0, [⟨74,459⟩]⟩, ⟨0, [⟨78,459⟩]⟩,
    ⟨0, [⟨82,458⟩]⟩, ⟨0, [⟨86,457⟩]⟩,
    ⟨0, [⟨90,456⟩]⟩, ⟨0, [⟨94,455⟩]⟩,
    ⟨0, [⟨99,454⟩]⟩, ⟨0, [⟨103,453⟩]⟩,
    ⟨34, [⟨0,32⟩, ⟨108,452⟩]⟩, ⟨53, [⟨0,54⟩, ⟨113,450⟩]⟩,
    ⟨67, [⟨0,69⟩, ⟨117,449⟩]⟩, ⟨79, [⟨0,81⟩, ⟨123,448⟩]⟩,
    ⟨89, [⟨0,91⟩, ⟨128,446⟩]⟩, ⟨99, [⟨0,100⟩, ⟨133,445⟩]⟩,
    ⟨109, [⟨0,108⟩, ⟨138,443⟩]⟩, ⟨118, [⟨0,115⟩, ⟨144,441⟩]⟩,
    ⟨126, [⟨0,121⟩, ⟨149,439⟩]⟩, ⟨134, [⟨0,127⟩, ⟨155,438⟩]⟩,
    ⟨142, [⟨0,133⟩, ⟨160,436⟩]⟩, ⟨150, [⟨0,138⟩, ⟨165,434⟩]⟩,
    ⟨157, [⟨0,144⟩, ⟨169,432⟩]⟩, ⟨164, [⟨0,149⟩, ⟨174,429⟩]⟩,
    ⟨171, [⟨0,154⟩, ⟨178,427⟩]⟩,
    ⟨177, [⟨0,160⟩, ⟨182,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment122_480 : Segment quarter 122 480 512 20045 :=
  Segment.checked 480 512 20045 [
    ⟨184, [⟨0,165⟩, ⟨185,423⟩]⟩, ⟨190, [⟨0,171⟩, ⟨188,420⟩]⟩,
    ⟨196, [⟨0,177⟩, ⟨188,192⟩, ⟨192,418⟩]⟩, ⟨202, [⟨0,180⟩, ⟨180,186⟩, ⟨186,192⟩, ⟨192,240⟩, ⟨240,415⟩]⟩,
    ⟨207, [⟨0,180⟩, ⟨180,192⟩, ⟨192,204⟩, ⟨204,413⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,204⟩, ⟨204,410⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,204⟩, ⟨204,288⟩, ⟨288,407⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,216⟩, ⟨216,405⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,216⟩, ⟨216,402⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,216⟩, ⟨216,399⟩]⟩,
    ⟨238, [⟨0,216⟩, ⟨216,240⟩, ⟨240,396⟩]⟩, ⟨242, [⟨0,216⟩, ⟨216,240⟩, ⟨240,393⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,240⟩, ⟨240,390⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,240⟩, ⟨240,387⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,240⟩, ⟨240,383⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,380⟩]⟩,
    ⟨262, [⟨0,240⟩, ⟨240,377⟩]⟩, ⟨265, [⟨0,240⟩, ⟨240,336⟩, ⟨336,373⟩]⟩,
    ⟨268, [⟨0,240⟩, ⟨240,288⟩, ⟨288,370⟩]⟩, ⟨272, [⟨0,240⟩, ⟨240,288⟩, ⟨288,366⟩]⟩,
    ⟨274, [⟨0,240⟩, ⟨240,288⟩, ⟨288,363⟩]⟩, ⟨277, [⟨0,240⟩, ⟨240,288⟩, ⟨288,359⟩]⟩,
    ⟨280, [⟨0,240⟩, ⟨240,288⟩, ⟨288,355⟩]⟩, ⟨282, [⟨0,240⟩, ⟨240,288⟩, ⟨288,351⟩]⟩,
    ⟨284, [⟨0,240⟩, ⟨240,288⟩, ⟨288,348⟩]⟩, ⟨286, [⟨0,240⟩, ⟨240,288⟩, ⟨288,344⟩]⟩,
    ⟨288, [⟨0,240⟩, ⟨240,288⟩, ⟨288,339⟩]⟩, ⟨289, [⟨0,240⟩, ⟨240,288⟩, ⟨288,335⟩]⟩,
    ⟨291, [⟨0,240⟩, ⟨240,288⟩, ⟨288,331⟩]⟩, ⟨292, [⟨0,240⟩, ⟨240,288⟩, ⟨288,326⟩]⟩,
    ⟨293, [⟨0,240⟩, ⟨240,288⟩, ⟨288,320⟩]⟩,
    ⟨294, [⟨0,192⟩, ⟨192,288⟩, ⟨288,313⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row122 : Segment quarter 122 0 512 149788 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment122_000 segment122_032) (Segment.join segment122_064 segment122_096)) (Segment.join (Segment.join segment122_128 segment122_160) (Segment.join segment122_192 segment122_224))) (Segment.join (Segment.join (Segment.join segment122_256 segment122_288) (Segment.join segment122_320 segment122_352)) (Segment.join (Segment.join segment122_384 segment122_416) (Segment.join segment122_448 segment122_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_000 : Segment quarter 123 0 32 19229 :=
  Segment.checked 0 32 19229 [
    ⟨294, [⟨0,277⟩]⟩, ⟨295, [⟨0,275⟩]⟩,
    ⟨295, [⟨0,274⟩]⟩, ⟨295, [⟨0,274⟩]⟩,
    ⟨294, [⟨0,273⟩]⟩, ⟨293, [⟨0,272⟩]⟩,
    ⟨293, [⟨0,272⟩]⟩, ⟨291, [⟨0,271⟩]⟩,
    ⟨290, [⟨0,270⟩]⟩, ⟨289, [⟨0,270⟩, ⟨297,314⟩]⟩,
    ⟨287, [⟨0,270⟩, ⟨289,322⟩]⟩, ⟨285, [⟨0,270⟩, ⟨282,327⟩]⟩,
    ⟨283, [⟨0,264⟩, ⟨264,270⟩, ⟨270,276⟩, ⟨276,332⟩]⟩, ⟨281, [⟨0,264⟩, ⟨264,276⟩, ⟨276,337⟩]⟩,
    ⟨279, [⟨0,240⟩, ⟨240,264⟩, ⟨264,288⟩, ⟨288,341⟩]⟩, ⟨276, [⟨0,240⟩, ⟨240,264⟩, ⟨264,345⟩]⟩,
    ⟨273, [⟨0,240⟩, ⟨240,264⟩, ⟨264,350⟩]⟩, ⟨271, [⟨0,240⟩, ⟨240,264⟩, ⟨264,353⟩]⟩,
    ⟨267, [⟨0,240⟩, ⟨240,264⟩, ⟨264,357⟩]⟩, ⟨264, [⟨0,240⟩, ⟨240,264⟩, ⟨264,361⟩]⟩,
    ⟨261, [⟨0,240⟩, ⟨240,264⟩, ⟨264,365⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,264⟩, ⟨264,368⟩]⟩,
    ⟨253, [⟨0,216⟩, ⟨216,240⟩, ⟨240,371⟩]⟩, ⟨249, [⟨0,216⟩, ⟨216,240⟩, ⟨240,375⟩]⟩,
    ⟨245, [⟨0,216⟩, ⟨216,228⟩, ⟨228,240⟩, ⟨240,378⟩]⟩, ⟨241, [⟨0,216⟩, ⟨216,228⟩, ⟨228,381⟩]⟩,
    ⟨236, [⟨0,216⟩, ⟨216,228⟩, ⟨228,384⟩]⟩, ⟨231, [⟨0,204⟩, ⟨204,216⟩, ⟨216,228⟩, ⟨228,388⟩]⟩,
    ⟨227, [⟨0,210⟩, ⟨210,213⟩, ⟨213,216⟩, ⟨216,240⟩, ⟨240,391⟩]⟩, ⟨221, [⟨0,203⟩, ⟨212,213⟩, ⟨213,394⟩]⟩,
    ⟨216, [⟨0,197⟩, ⟨212,396⟩]⟩,
    ⟨211, [⟨0,191⟩, ⟨210,399⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_032 : Segment quarter 123 32 64 14800 :=
  Segment.checked 32 64 14800 [
    ⟨205, [⟨0,186⟩, ⟨206,402⟩]⟩, ⟨199, [⟨0,181⟩, ⟨203,405⟩]⟩,
    ⟨193, [⟨0,176⟩, ⟨199,407⟩]⟩, ⟨187, [⟨0,171⟩, ⟨195,410⟩]⟩,
    ⟨181, [⟨0,166⟩, ⟨191,412⟩]⟩, ⟨174, [⟨0,161⟩, ⟨186,415⟩]⟩,
    ⟨167, [⟨0,156⟩, ⟨182,417⟩]⟩, ⟨160, [⟨0,151⟩, ⟨177,419⟩]⟩,
    ⟨153, [⟨0,145⟩, ⟨172,421⟩]⟩, ⟨145, [⟨0,140⟩, ⟨167,424⟩]⟩,
    ⟨137, [⟨0,134⟩, ⟨162,426⟩]⟩, ⟨129, [⟨0,128⟩, ⟨156,428⟩]⟩,
    ⟨121, [⟨0,121⟩, ⟨151,430⟩]⟩, ⟨112, [⟨0,113⟩, ⟨146,431⟩]⟩,
    ⟨102, [⟨0,105⟩, ⟨140,433⟩]⟩, ⟨92, [⟨0,96⟩, ⟨135,435⟩]⟩,
    ⟨81, [⟨0,85⟩, ⟨130,437⟩]⟩, ⟨69, [⟨0,73⟩, ⟨125,438⟩]⟩,
    ⟨54, [⟨0,57⟩, ⟨121,440⟩]⟩, ⟨35, [⟨0,35⟩, ⟨116,441⟩]⟩,
    ⟨0, [⟨112,442⟩]⟩, ⟨0, [⟨107,444⟩]⟩,
    ⟨0, [⟨103,445⟩]⟩, ⟨0, [⟨99,446⟩]⟩,
    ⟨0, [⟨94,447⟩]⟩, ⟨0, [⟨90,448⟩]⟩,
    ⟨0, [⟨86,449⟩]⟩, ⟨0, [⟨82,450⟩]⟩,
    ⟨0, [⟨78,450⟩]⟩, ⟨0, [⟨74,451⟩]⟩,
    ⟨0, [⟨71,452⟩]⟩,
    ⟨0, [⟨67,452⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_064 : Segment quarter 123 64 96 13899 :=
  Segment.checked 64 96 13899 [
    ⟨0, [⟨63,453⟩]⟩, ⟨0, [⟨60,453⟩]⟩,
    ⟨0, [⟨56,453⟩]⟩, ⟨0, [⟨53,453⟩]⟩,
    ⟨0, [⟨49,453⟩]⟩, ⟨0, [⟨46,453⟩]⟩,
    ⟨0, [⟨43,453⟩]⟩, ⟨0, [⟨40,453⟩]⟩,
    ⟨0, [⟨37,453⟩]⟩, ⟨0, [⟨34,452⟩]⟩,
    ⟨0, [⟨31,452⟩]⟩, ⟨0, [⟨28,451⟩]⟩,
    ⟨0, [⟨25,451⟩]⟩, ⟨0, [⟨23,450⟩]⟩,
    ⟨0, [⟨21,449⟩]⟩, ⟨0, [⟨18,448⟩]⟩,
    ⟨0, [⟨16,448⟩]⟩, ⟨0, [⟨15,446⟩]⟩,
    ⟨0, [⟨13,445⟩]⟩, ⟨0, [⟨12,444⟩]⟩,
    ⟨0, [⟨10,443⟩]⟩, ⟨0, [⟨10,442⟩]⟩,
    ⟨0, [⟨9,440⟩]⟩, ⟨0, [⟨9,439⟩]⟩,
    ⟨0, [⟨9,437⟩]⟩, ⟨20, [⟨9,435⟩]⟩,
    ⟨43, [⟨9,433⟩]⟩, ⟨58, [⟨8,431⟩]⟩,
    ⟨70, [⟨8,429⟩]⟩, ⟨80, [⟨7,427⟩]⟩,
    ⟨89, [⟨5,425⟩]⟩,
    ⟨98, [⟨0,423⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_096 : Segment quarter 123 96 128 17437 :=
  Segment.checked 96 128 17437 [
    ⟨106, [⟨0,421⟩]⟩, ⟨113, [⟨0,418⟩]⟩,
    ⟨120, [⟨0,416⟩]⟩, ⟨127, [⟨0,413⟩]⟩,
    ⟨133, [⟨0,410⟩]⟩, ⟨139, [⟨0,408⟩]⟩,
    ⟨145, [⟨0,405⟩]⟩, ⟨150, [⟨0,402⟩]⟩,
    ⟨155, [⟨0,399⟩]⟩, ⟨160, [⟨0,396⟩]⟩,
    ⟨165, [⟨0,392⟩]⟩, ⟨169, [⟨0,389⟩]⟩,
    ⟨173, [⟨0,386⟩]⟩, ⟨177, [⟨0,382⟩]⟩,
    ⟨181, [⟨0,379⟩]⟩, ⟨184, [⟨0,375⟩]⟩,
    ⟨188, [⟨0,371⟩]⟩, ⟨191, [⟨0,367⟩]⟩,
    ⟨193, [⟨0,363⟩]⟩, ⟨196, [⟨0,359⟩]⟩,
    ⟨198, [⟨0,355⟩]⟩, ⟨200, [⟨0,351⟩]⟩,
    ⟨202, [⟨0,347⟩]⟩, ⟨204, [⟨0,342⟩]⟩,
    ⟨205, [⟨0,338⟩]⟩, ⟨206, [⟨0,333⟩]⟩,
    ⟨207, [⟨0,328⟩]⟩, ⟨208, [⟨0,323⟩]⟩,
    ⟨208, [⟨0,318⟩]⟩, ⟨208, [⟨0,313⟩]⟩,
    ⟨208, [⟨0,308⟩]⟩,
    ⟨208, [⟨0,303⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_128 : Segment quarter 123 128 160 9485 :=
  Segment.checked 128 160 9485 [
    ⟨207, [⟨0,297⟩]⟩, ⟨206, [⟨0,292⟩]⟩,
    ⟨204, [⟨0,286⟩]⟩, ⟨203, [⟨0,280⟩]⟩,
    ⟨201, [⟨0,274⟩]⟩, ⟨198, [⟨0,268⟩]⟩,
    ⟨196, [⟨0,261⟩]⟩, ⟨193, [⟨0,255⟩]⟩,
    ⟨190, [⟨0,248⟩]⟩, ⟨187, [⟨0,241⟩]⟩,
    ⟨183, [⟨0,234⟩]⟩, ⟨179, [⟨0,227⟩]⟩,
    ⟨174, [⟨0,219⟩]⟩, ⟨169, [⟨0,211⟩]⟩,
    ⟨164, [⟨0,203⟩]⟩, ⟨158, [⟨0,194⟩]⟩,
    ⟨152, [⟨0,185⟩]⟩, ⟨145, [⟨0,176⟩]⟩,
    ⟨138, [⟨0,166⟩]⟩, ⟨130, [⟨0,155⟩]⟩,
    ⟨121, [⟨0,144⟩]⟩, ⟨112, [⟨0,132⟩]⟩,
    ⟨101, [⟨0,118⟩]⟩, ⟨88, [⟨0,103⟩]⟩,
    ⟨73, [⟨0,85⟩]⟩, ⟨54, [⟨0,62⟩]⟩,
    ⟨21, [⟨0,22⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_160 : Segment quarter 123 160 192 0 :=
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
theorem segment123_192 : Segment quarter 123 192 224 0 :=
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
theorem segment123_224 : Segment quarter 123 224 256 0 :=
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
theorem segment123_256 : Segment quarter 123 256 288 0 :=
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
theorem segment123_288 : Segment quarter 123 288 320 0 :=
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
theorem segment123_320 : Segment quarter 123 320 352 0 :=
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
theorem segment123_352 : Segment quarter 123 352 384 7782 :=
  Segment.checked 352 384 7782 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨38, [⟨0,43⟩]⟩,
    ⟨63, [⟨0,72⟩]⟩, ⟨80, [⟨0,93⟩]⟩,
    ⟨94, [⟨0,110⟩]⟩, ⟨106, [⟨0,125⟩]⟩,
    ⟨117, [⟨0,138⟩]⟩, ⟨126, [⟨0,150⟩]⟩,
    ⟨135, [⟨0,161⟩]⟩, ⟨143, [⟨0,171⟩]⟩,
    ⟨150, [⟨0,181⟩]⟩, ⟨157, [⟨0,190⟩]⟩,
    ⟨163, [⟨0,199⟩]⟩, ⟨168, [⟨0,208⟩]⟩,
    ⟨174, [⟨0,216⟩]⟩, ⟨179, [⟨0,224⟩]⟩,
    ⟨183, [⟨0,231⟩]⟩, ⟨187, [⟨0,239⟩]⟩,
    ⟨191, [⟨0,246⟩]⟩, ⟨195, [⟨0,253⟩]⟩,
    ⟨198, [⟨0,259⟩]⟩, ⟨201, [⟨0,266⟩]⟩,
    ⟨203, [⟨0,272⟩]⟩,
    ⟨206, [⟨0,278⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_384 : Segment quarter 123 384 416 17669 :=
  Segment.checked 384 416 17669 [
    ⟨208, [⟨0,284⟩]⟩, ⟨209, [⟨0,290⟩]⟩,
    ⟨211, [⟨0,296⟩]⟩, ⟨212, [⟨0,302⟩]⟩,
    ⟨213, [⟨0,307⟩]⟩, ⟨214, [⟨0,313⟩]⟩,
    ⟨214, [⟨0,318⟩]⟩, ⟨214, [⟨0,323⟩]⟩,
    ⟨214, [⟨0,328⟩]⟩, ⟨213, [⟨0,333⟩]⟩,
    ⟨212, [⟨0,338⟩]⟩, ⟨211, [⟨0,342⟩]⟩,
    ⟨210, [⟨0,347⟩]⟩, ⟨209, [⟨0,351⟩]⟩,
    ⟨207, [⟨0,356⟩]⟩, ⟨205, [⟨0,360⟩]⟩,
    ⟨203, [⟨0,364⟩]⟩, ⟨201, [⟨0,368⟩]⟩,
    ⟨198, [⟨0,372⟩]⟩, ⟨195, [⟨0,376⟩]⟩,
    ⟨192, [⟨0,380⟩]⟩, ⟨189, [⟨0,384⟩]⟩,
    ⟨185, [⟨0,387⟩]⟩, ⟨182, [⟨0,391⟩]⟩,
    ⟨178, [⟨0,394⟩]⟩, ⟨174, [⟨0,398⟩]⟩,
    ⟨169, [⟨0,401⟩]⟩, ⟨165, [⟨0,404⟩]⟩,
    ⟨160, [⟨0,407⟩]⟩, ⟨155, [⟨0,410⟩]⟩,
    ⟨150, [⟨0,413⟩]⟩,
    ⟨144, [⟨0,416⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_416 : Segment quarter 123 416 448 15008 :=
  Segment.checked 416 448 15008 [
    ⟨138, [⟨0,419⟩]⟩, ⟨132, [⟨0,421⟩]⟩,
    ⟨126, [⟨0,424⟩]⟩, ⟨119, [⟨0,426⟩]⟩,
    ⟨112, [⟨0,429⟩]⟩, ⟨105, [⟨0,431⟩]⟩,
    ⟨97, [⟨0,433⟩]⟩, ⟨88, [⟨5,435⟩]⟩,
    ⟨79, [⟨7,437⟩]⟩, ⟨69, [⟨8,439⟩]⟩,
    ⟨57, [⟨9,441⟩]⟩, ⟨42, [⟨9,443⟩]⟩,
    ⟨20, [⟨9,445⟩]⟩, ⟨0, [⟨9,446⟩]⟩,
    ⟨0, [⟨9,448⟩]⟩, ⟨0, [⟨10,449⟩]⟩,
    ⟨0, [⟨10,451⟩]⟩, ⟨0, [⟨11,452⟩]⟩,
    ⟨0, [⟨12,453⟩]⟩, ⟨0, [⟨13,454⟩]⟩,
    ⟨0, [⟨15,455⟩]⟩, ⟨0, [⟨17,456⟩]⟩,
    ⟨0, [⟨19,457⟩]⟩, ⟨0, [⟨21,458⟩]⟩,
    ⟨0, [⟨24,459⟩]⟩, ⟨0, [⟨26,459⟩]⟩,
    ⟨0, [⟨29,460⟩]⟩, ⟨0, [⟨32,460⟩]⟩,
    ⟨0, [⟨34,461⟩]⟩, ⟨0, [⟨37,461⟩]⟩,
    ⟨0, [⟨41,461⟩]⟩,
    ⟨0, [⟨44,461⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_448 : Segment quarter 123 448 480 14545 :=
  Segment.checked 448 480 14545 [
    ⟨0, [⟨47,461⟩]⟩, ⟨0, [⟨50,461⟩]⟩,
    ⟨0, [⟨54,461⟩]⟩, ⟨0, [⟨57,461⟩]⟩,
    ⟨0, [⟨61,460⟩]⟩, ⟨0, [⟨65,460⟩]⟩,
    ⟨0, [⟨68,459⟩]⟩, ⟨0, [⟨72,459⟩]⟩,
    ⟨0, [⟨76,458⟩]⟩, ⟨0, [⟨80,457⟩]⟩,
    ⟨0, [⟨84,457⟩]⟩, ⟨0, [⟨88,456⟩]⟩,
    ⟨0, [⟨93,455⟩]⟩, ⟨0, [⟨97,454⟩]⟩,
    ⟨0, [⟨101,453⟩]⟩, ⟨16, [⟨106,451⟩]⟩,
    ⟨42, [⟨0,43⟩, ⟨110,450⟩]⟩, ⟨59, [⟨0,61⟩, ⟨115,449⟩]⟩,
    ⟨72, [⟨0,74⟩, ⟨120,447⟩]⟩, ⟨83, [⟨0,86⟩, ⟨125,446⟩]⟩,
    ⟨94, [⟨0,95⟩, ⟨131,444⟩]⟩, ⟨104, [⟨0,104⟩, ⟨136,443⟩]⟩,
    ⟨113, [⟨0,111⟩, ⟨141,441⟩]⟩, ⟨121, [⟨0,118⟩, ⟨147,439⟩]⟩,
    ⟨130, [⟨0,124⟩, ⟨152,438⟩]⟩, ⟨138, [⟨0,130⟩, ⟨157,436⟩]⟩,
    ⟨145, [⟨0,136⟩, ⟨162,434⟩]⟩, ⟨153, [⟨0,141⟩, ⟨167,432⟩]⟩,
    ⟨160, [⟨0,147⟩, ⟨172,430⟩]⟩, ⟨167, [⟨0,152⟩, ⟨176,427⟩]⟩,
    ⟨174, [⟨0,157⟩, ⟨180,425⟩]⟩,
    ⟨180, [⟨0,162⟩, ⟨184,423⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment123_480 : Segment quarter 123 480 512 19968 :=
  Segment.checked 480 512 19968 [
    ⟨187, [⟨0,168⟩, ⟨187,420⟩]⟩, ⟨193, [⟨0,174⟩, ⟨190,418⟩]⟩,
    ⟨199, [⟨0,180⟩, ⟨190,192⟩, ⟨192,416⟩]⟩, ⟨204, [⟨0,186⟩, ⟨186,192⟩, ⟨192,204⟩, ⟨204,413⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,204⟩, ⟨204,410⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,204⟩, ⟨204,408⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,204⟩, ⟨204,240⟩, ⟨240,405⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,216⟩, ⟨216,402⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,216⟩, ⟨216,399⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,216⟩, ⟨216,288⟩, ⟨288,396⟩]⟩,
    ⟨240, [⟨0,216⟩, ⟨216,240⟩, ⟨240,393⟩]⟩, ⟨244, [⟨0,216⟩, ⟨216,240⟩, ⟨240,390⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,240⟩, ⟨240,387⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,384⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,381⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,377⟩]⟩,
    ⟨263, [⟨0,240⟩, ⟨240,336⟩, ⟨336,374⟩]⟩, ⟨267, [⟨0,240⟩, ⟨240,288⟩, ⟨288,370⟩]⟩,
    ⟨270, [⟨0,240⟩, ⟨240,288⟩, ⟨288,367⟩]⟩, ⟨273, [⟨0,240⟩, ⟨240,288⟩, ⟨288,363⟩]⟩,
    ⟨276, [⟨0,240⟩, ⟨240,288⟩, ⟨288,360⟩]⟩, ⟨278, [⟨0,240⟩, ⟨240,288⟩, ⟨288,356⟩]⟩,
    ⟨281, [⟨0,240⟩, ⟨240,288⟩, ⟨288,352⟩]⟩, ⟨283, [⟨0,240⟩, ⟨240,288⟩, ⟨288,348⟩]⟩,
    ⟨285, [⟨0,240⟩, ⟨240,288⟩, ⟨288,344⟩]⟩, ⟨287, [⟨0,240⟩, ⟨240,288⟩, ⟨288,340⟩]⟩,
    ⟨288, [⟨0,240⟩, ⟨240,288⟩, ⟨288,336⟩]⟩, ⟨290, [⟨0,240⟩, ⟨240,288⟩, ⟨288,331⟩]⟩,
    ⟨291, [⟨0,240⟩, ⟨240,288⟩, ⟨288,326⟩]⟩, ⟨292, [⟨0,240⟩, ⟨240,288⟩, ⟨288,321⟩]⟩,
    ⟨293, [⟨0,264⟩, ⟨264,288⟩, ⟨288,315⟩]⟩,
    ⟨294, [⟨0,279⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row123 : Segment quarter 123 0 512 149822 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment123_000 segment123_032) (Segment.join segment123_064 segment123_096)) (Segment.join (Segment.join segment123_128 segment123_160) (Segment.join segment123_192 segment123_224))) (Segment.join (Segment.join (Segment.join segment123_256 segment123_288) (Segment.join segment123_320 segment123_352)) (Segment.join (Segment.join segment123_384 segment123_416) (Segment.join segment123_448 segment123_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_000 : Segment quarter 124 0 32 19311 :=
  Segment.checked 0 32 19311 [
    ⟨295, [⟨0,275⟩]⟩, ⟨295, [⟨0,274⟩]⟩,
    ⟨295, [⟨0,274⟩]⟩, ⟨294, [⟨0,273⟩]⟩,
    ⟨294, [⟨0,273⟩]⟩, ⟨293, [⟨0,272⟩]⟩,
    ⟨292, [⟨0,272⟩]⟩, ⟨291, [⟨0,271⟩]⟩,
    ⟨290, [⟨0,271⟩, ⟨298,313⟩]⟩, ⟨288, [⟨0,271⟩, ⟨289,321⟩]⟩,
    ⟨286, [⟨0,272⟩, ⟨281,327⟩]⟩, ⟨284, [⟨0,264⟩, ⟨264,276⟩, ⟨276,332⟩]⟩,
    ⟨282, [⟨0,264⟩, ⟨264,276⟩, ⟨276,336⟩]⟩, ⟨280, [⟨0,240⟩, ⟨240,264⟩, ⟨264,288⟩, ⟨288,341⟩]⟩,
    ⟨278, [⟨0,240⟩, ⟨240,264⟩, ⟨264,345⟩]⟩, ⟨275, [⟨0,240⟩, ⟨240,264⟩, ⟨264,349⟩]⟩,
    ⟨272, [⟨0,240⟩, ⟨240,264⟩, ⟨264,353⟩]⟩, ⟨269, [⟨0,240⟩, ⟨240,264⟩, ⟨264,357⟩]⟩,
    ⟨266, [⟨0,240⟩, ⟨240,264⟩, ⟨264,360⟩]⟩, ⟨263, [⟨0,240⟩, ⟨240,264⟩, ⟨264,364⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,264⟩, ⟨264,368⟩]⟩, ⟨255, [⟨0,216⟩, ⟨216,240⟩, ⟨240,371⟩]⟩,
    ⟨251, [⟨0,216⟩, ⟨216,240⟩, ⟨240,374⟩]⟩, ⟨247, [⟨0,216⟩, ⟨216,240⟩, ⟨240,378⟩]⟩,
    ⟨243, [⟨0,216⟩, ⟨216,228⟩, ⟨228,288⟩, ⟨288,381⟩]⟩, ⟨239, [⟨0,216⟩, ⟨216,228⟩, ⟨228,384⟩]⟩,
    ⟨234, [⟨0,216⟩, ⟨216,228⟩, ⟨228,387⟩]⟩, ⟨229, [⟨0,204⟩, ⟨204,216⟩, ⟨216,228⟩, ⟨228,390⟩]⟩,
    ⟨224, [⟨0,204⟩, ⟨204,210⟩, ⟨210,216⟩, ⟨216,393⟩]⟩, ⟨219, [⟨0,200⟩, ⟨210,216⟩, ⟨216,396⟩]⟩,
    ⟨214, [⟨0,194⟩, ⟨210,399⟩]⟩,
    ⟨208, [⟨0,189⟩, ⟨207,402⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_032 : Segment quarter 124 32 64 14773 :=
  Segment.checked 32 64 14773 [
    ⟨202, [⟨0,184⟩, ⟨204,404⟩]⟩, ⟨197, [⟨0,179⟩, ⟨200,407⟩]⟩,
    ⟨190, [⟨0,174⟩, ⟨196,410⟩]⟩, ⟨184, [⟨0,169⟩, ⟨192,412⟩]⟩,
    ⟨178, [⟨0,163⟩, ⟨188,415⟩]⟩, ⟨171, [⟨0,158⟩, ⟨184,417⟩]⟩,
    ⟨164, [⟨0,153⟩, ⟨179,419⟩]⟩, ⟨157, [⟨0,148⟩, ⟨174,421⟩]⟩,
    ⟨150, [⟨0,142⟩, ⟨169,424⟩]⟩, ⟨142, [⟨0,137⟩, ⟨164,426⟩]⟩,
    ⟨134, [⟨0,131⟩, ⟨159,428⟩]⟩, ⟨126, [⟨0,124⟩, ⟨153,430⟩]⟩,
    ⟨117, [⟨0,117⟩, ⟨148,432⟩]⟩, ⟨108, [⟨0,110⟩, ⟨143,433⟩]⟩,
    ⟨98, [⟨0,101⟩, ⟨138,435⟩]⟩, ⟨88, [⟨0,91⟩, ⟨133,437⟩]⟩,
    ⟨76, [⟨0,80⟩, ⟨128,438⟩]⟩, ⟨63, [⟨0,66⟩, ⟨123,440⟩]⟩,
    ⟨47, [⟨0,49⟩, ⟨118,441⟩]⟩, ⟨24, [⟨0,20⟩, ⟨113,443⟩]⟩,
    ⟨0, [⟨109,444⟩]⟩, ⟨0, [⟨105,445⟩]⟩,
    ⟨0, [⟨100,446⟩]⟩, ⟨0, [⟨96,447⟩]⟩,
    ⟨0, [⟨92,448⟩]⟩, ⟨0, [⟨88,449⟩]⟩,
    ⟨0, [⟨84,450⟩]⟩, ⟨0, [⟨80,451⟩]⟩,
    ⟨0, [⟨76,452⟩]⟩, ⟨0, [⟨72,452⟩]⟩,
    ⟨0, [⟨68,453⟩]⟩,
    ⟨0, [⟨65,453⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_064 : Segment quarter 124 64 96 14016 :=
  Segment.checked 64 96 14016 [
    ⟨0, [⟨61,454⟩]⟩, ⟨0, [⟨57,454⟩]⟩,
    ⟨0, [⟨54,454⟩]⟩, ⟨0, [⟨51,454⟩]⟩,
    ⟨0, [⟨47,454⟩]⟩, ⟨0, [⟨44,454⟩]⟩,
    ⟨0, [⟨41,454⟩]⟩, ⟨0, [⟨38,454⟩]⟩,
    ⟨0, [⟨35,453⟩]⟩, ⟨0, [⟨32,453⟩]⟩,
    ⟨0, [⟨29,453⟩]⟩, ⟨0, [⟨26,452⟩]⟩,
    ⟨0, [⟨24,451⟩]⟩, ⟨0, [⟨21,451⟩]⟩,
    ⟨0, [⟨19,450⟩]⟩, ⟨0, [⟨17,449⟩]⟩,
    ⟨0, [⟨15,448⟩]⟩, ⟨0, [⟨14,447⟩]⟩,
    ⟨0, [⟨12,446⟩]⟩, ⟨0, [⟨11,444⟩]⟩,
    ⟨0, [⟨10,443⟩]⟩, ⟨0, [⟨9,442⟩]⟩,
    ⟨0, [⟨9,440⟩]⟩, ⟨0, [⟨9,439⟩]⟩,
    ⟨0, [⟨9,437⟩]⟩, ⟨37, [⟨9,435⟩]⟩,
    ⟨53, [⟨8,433⟩]⟩, ⟨66, [⟨8,431⟩]⟩,
    ⟨77, [⟨7,429⟩]⟩, ⟨86, [⟨6,427⟩]⟩,
    ⟨95, [⟨2,425⟩]⟩,
    ⟨103, [⟨0,423⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_096 : Segment quarter 124 96 128 17484 :=
  Segment.checked 96 128 17484 [
    ⟨111, [⟨0,420⟩]⟩, ⟨118, [⟨0,418⟩]⟩,
    ⟨125, [⟨0,415⟩]⟩, ⟨131, [⟨0,413⟩]⟩,
    ⟨137, [⟨0,410⟩]⟩, ⟨143, [⟨0,407⟩]⟩,
    ⟨148, [⟨0,404⟩]⟩, ⟨154, [⟨0,401⟩]⟩,
    ⟨159, [⟨0,398⟩]⟩, ⟨163, [⟨0,395⟩]⟩,
    ⟨168, [⟨0,392⟩]⟩, ⟨172, [⟨0,388⟩]⟩,
    ⟨176, [⟨0,385⟩]⟩, ⟨180, [⟨0,381⟩]⟩,
    ⟨183, [⟨0,378⟩]⟩, ⟨187, [⟨0,374⟩]⟩,
    ⟨190, [⟨0,370⟩]⟩, ⟨193, [⟨0,366⟩]⟩,
    ⟨195, [⟨0,362⟩]⟩, ⟨198, [⟨0,358⟩]⟩,
    ⟨200, [⟨0,354⟩]⟩, ⟨202, [⟨0,350⟩]⟩,
    ⟨204, [⟨0,345⟩]⟩, ⟨205, [⟨0,341⟩]⟩,
    ⟨206, [⟨0,336⟩]⟩, ⟨207, [⟨0,331⟩]⟩,
    ⟨208, [⟨0,327⟩]⟩, ⟨209, [⟨0,322⟩]⟩,
    ⟨209, [⟨0,317⟩]⟩, ⟨209, [⟨0,312⟩]⟩,
    ⟨209, [⟨0,306⟩]⟩,
    ⟨208, [⟨0,301⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_128 : Segment quarter 124 128 160 9280 :=
  Segment.checked 128 160 9280 [
    ⟨207, [⟨0,295⟩]⟩, ⟨206, [⟨0,290⟩]⟩,
    ⟨204, [⟨0,284⟩]⟩, ⟨202, [⟨0,278⟩]⟩,
    ⟨200, [⟨0,272⟩]⟩, ⟨198, [⟨0,265⟩]⟩,
    ⟨195, [⟨0,259⟩]⟩, ⟨192, [⟨0,252⟩]⟩,
    ⟨189, [⟨0,246⟩]⟩, ⟨185, [⟨0,239⟩]⟩,
    ⟨181, [⟨0,231⟩]⟩, ⟨177, [⟨0,224⟩]⟩,
    ⟨173, [⟨0,216⟩]⟩, ⟨167, [⟨0,208⟩]⟩,
    ⟨162, [⟨0,200⟩]⟩, ⟨156, [⟨0,191⟩]⟩,
    ⟨150, [⟨0,182⟩]⟩, ⟨143, [⟨0,172⟩]⟩,
    ⟨135, [⟨0,162⟩]⟩, ⟨127, [⟨0,151⟩]⟩,
    ⟨118, [⟨0,139⟩]⟩, ⟨108, [⟨0,126⟩]⟩,
    ⟨96, [⟨0,112⟩]⟩, ⟨83, [⟨0,96⟩]⟩,
    ⟨66, [⟨0,76⟩]⟩, ⟨44, [⟨0,50⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_160 : Segment quarter 124 160 192 0 :=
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
theorem segment124_192 : Segment quarter 124 192 224 0 :=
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
theorem segment124_224 : Segment quarter 124 224 256 0 :=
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
theorem segment124_256 : Segment quarter 124 256 288 0 :=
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
theorem segment124_288 : Segment quarter 124 288 320 0 :=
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
theorem segment124_320 : Segment quarter 124 320 352 0 :=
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
theorem segment124_352 : Segment quarter 124 352 384 7941 :=
  Segment.checked 352 384 7941 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨50, [⟨0,56⟩]⟩,
    ⟨70, [⟨0,81⟩]⟩, ⟨86, [⟨0,100⟩]⟩,
    ⟨99, [⟨0,116⟩]⟩, ⟨111, [⟨0,130⟩]⟩,
    ⟨121, [⟨0,142⟩]⟩, ⟨130, [⟨0,154⟩]⟩,
    ⟨138, [⟨0,165⟩]⟩, ⟨145, [⟨0,175⟩]⟩,
    ⟨152, [⟨0,185⟩]⟩, ⟨159, [⟨0,194⟩]⟩,
    ⟨165, [⟨0,202⟩]⟩, ⟨170, [⟨0,211⟩]⟩,
    ⟨175, [⟨0,219⟩]⟩, ⟨180, [⟨0,227⟩]⟩,
    ⟨184, [⟨0,234⟩]⟩, ⟨188, [⟨0,241⟩]⟩,
    ⟨192, [⟨0,248⟩]⟩, ⟨196, [⟨0,255⟩]⟩,
    ⟨199, [⟨0,262⟩]⟩, ⟨201, [⟨0,268⟩]⟩,
    ⟨204, [⟨0,274⟩]⟩,
    ⟨206, [⟨0,281⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_384 : Segment quarter 124 384 416 17657 :=
  Segment.checked 384 416 17657 [
    ⟨208, [⟨0,287⟩]⟩, ⟨210, [⟨0,292⟩]⟩,
    ⟨211, [⟨0,298⟩]⟩, ⟨212, [⟨0,304⟩]⟩,
    ⟨213, [⟨0,309⟩]⟩, ⟨213, [⟨0,314⟩]⟩,
    ⟨214, [⟨0,320⟩]⟩, ⟨213, [⟨0,325⟩]⟩,
    ⟨213, [⟨0,330⟩]⟩, ⟨212, [⟨0,334⟩]⟩,
    ⟨211, [⟨0,339⟩]⟩, ⟨210, [⟨0,344⟩]⟩,
    ⟨209, [⟨0,348⟩]⟩, ⟨207, [⟨0,353⟩]⟩,
    ⟨205, [⟨0,357⟩]⟩, ⟨203, [⟨0,361⟩]⟩,
    ⟨201, [⟨0,365⟩]⟩, ⟨199, [⟨0,370⟩]⟩,
    ⟨196, [⟨0,373⟩]⟩, ⟨193, [⟨0,377⟩]⟩,
    ⟨190, [⟨0,381⟩]⟩, ⟨187, [⟨0,385⟩]⟩,
    ⟨183, [⟨0,388⟩]⟩, ⟨179, [⟨0,392⟩]⟩,
    ⟨175, [⟨0,395⟩]⟩, ⟨171, [⟨0,398⟩]⟩,
    ⟨166, [⟨0,402⟩]⟩, ⟨162, [⟨0,405⟩]⟩,
    ⟨157, [⟨0,408⟩]⟩, ⟨152, [⟨0,411⟩]⟩,
    ⟨146, [⟨0,414⟩]⟩,
    ⟨141, [⟨0,416⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_416 : Segment quarter 124 416 448 14882 :=
  Segment.checked 416 448 14882 [
    ⟨135, [⟨0,419⟩]⟩, ⟨128, [⟨0,422⟩]⟩,
    ⟨122, [⟨0,424⟩]⟩, ⟨115, [⟨0,427⟩]⟩,
    ⟨107, [⟨0,429⟩]⟩, ⟨100, [⟨0,431⟩]⟩,
    ⟨91, [⟨4,434⟩]⟩, ⟨82, [⟨7,436⟩]⟩,
    ⟨72, [⟨8,438⟩]⟩, ⟨61, [⟨9,440⟩]⟩,
    ⟨48, [⟨9,441⟩]⟩, ⟨29, [⟨9,443⟩]⟩,
    ⟨0, [⟨9,445⟩]⟩, ⟨0, [⟨9,446⟩]⟩,
    ⟨0, [⟨9,448⟩]⟩, ⟨0, [⟨10,449⟩]⟩,
    ⟨0, [⟨11,451⟩]⟩, ⟨0, [⟨12,452⟩]⟩,
    ⟨0, [⟨13,453⟩]⟩, ⟨0, [⟨14,454⟩]⟩,
    ⟨0, [⟨16,455⟩]⟩, ⟨0, [⟨18,456⟩]⟩,
    ⟨0, [⟨20,457⟩]⟩, ⟨0, [⟨23,457⟩]⟩,
    ⟨0, [⟨25,458⟩]⟩, ⟨0, [⟨28,459⟩]⟩,
    ⟨0, [⟨31,459⟩]⟩, ⟨0, [⟨33,460⟩]⟩,
    ⟨0, [⟨36,460⟩]⟩, ⟨0, [⟨39,460⟩]⟩,
    ⟨0, [⟨43,460⟩]⟩,
    ⟨0, [⟨46,460⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_448 : Segment quarter 124 448 480 14571 :=
  Segment.checked 448 480 14571 [
    ⟨0, [⟨49,460⟩]⟩, ⟨0, [⟨53,460⟩]⟩,
    ⟨0, [⟨56,460⟩]⟩, ⟨0, [⟨60,460⟩]⟩,
    ⟨0, [⟨63,459⟩]⟩, ⟨0, [⟨67,459⟩]⟩,
    ⟨0, [⟨71,458⟩]⟩, ⟨0, [⟨75,458⟩]⟩,
    ⟨0, [⟨79,457⟩]⟩, ⟨0, [⟨83,456⟩]⟩,
    ⟨0, [⟨87,455⟩]⟩, ⟨0, [⟨91,454⟩]⟩,
    ⟨0, [⟨95,453⟩]⟩, ⟨0, [⟨99,452⟩]⟩,
    ⟨0, [⟨104,451⟩]⟩, ⟨29, [⟨0,26⟩, ⟨108,450⟩]⟩,
    ⟨50, [⟨0,51⟩, ⟨113,449⟩]⟩, ⟨64, [⟨0,67⟩, ⟨118,447⟩]⟩,
    ⟨77, [⟨0,80⟩, ⟨123,446⟩]⟩, ⟨88, [⟨0,90⟩, ⟨128,444⟩]⟩,
    ⟨98, [⟨0,99⟩, ⟨133,443⟩]⟩, ⟨108, [⟨0,107⟩, ⟨139,441⟩]⟩,
    ⟨117, [⟨0,115⟩, ⟨144,439⟩]⟩, ⟨125, [⟨0,121⟩, ⟨150,437⟩]⟩,
    ⟨133, [⟨0,127⟩, ⟨155,436⟩]⟩, ⟨141, [⟨0,133⟩, ⟨160,434⟩]⟩,
    ⟨149, [⟨0,139⟩, ⟨165,432⟩]⟩, ⟨156, [⟨0,144⟩, ⟨170,430⟩]⟩,
    ⟨163, [⟨0,149⟩, ⟨174,427⟩]⟩, ⟨170, [⟨0,155⟩, ⟨179,425⟩]⟩,
    ⟨177, [⟨0,160⟩, ⟨183,423⟩]⟩,
    ⟨183, [⟨0,165⟩, ⟨187,421⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment124_480 : Segment quarter 124 480 512 19893 :=
  Segment.checked 480 512 19893 [
    ⟨189, [⟨0,171⟩, ⟨190,418⟩]⟩, ⟨195, [⟨0,176⟩, ⟨192,416⟩]⟩,
    ⟨201, [⟨0,182⟩, ⟨192,198⟩, ⟨198,413⟩]⟩, ⟨207, [⟨0,186⟩, ⟨186,192⟩, ⟨192,198⟩, ⟨198,411⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,204⟩, ⟨204,408⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,204⟩, ⟨204,240⟩, ⟨240,405⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,216⟩, ⟨216,402⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,216⟩, ⟨216,400⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,216⟩, ⟨216,288⟩, ⟨288,397⟩]⟩, ⟨237, [⟨0,216⟩, ⟨216,240⟩, ⟨240,394⟩]⟩,
    ⟨242, [⟨0,216⟩, ⟨216,240⟩, ⟨240,391⟩]⟩, ⟨246, [⟨0,216⟩, ⟨216,240⟩, ⟨240,388⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,240⟩, ⟨240,384⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,381⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,378⟩]⟩, ⟨262, [⟨0,240⟩, ⟨240,374⟩]⟩,
    ⟨265, [⟨0,240⟩, ⟨240,288⟩, ⟨288,371⟩]⟩, ⟨268, [⟨0,240⟩, ⟨240,288⟩, ⟨288,368⟩]⟩,
    ⟨271, [⟨0,240⟩, ⟨240,288⟩, ⟨288,364⟩]⟩, ⟨274, [⟨0,240⟩, ⟨240,288⟩, ⟨288,360⟩]⟩,
    ⟨277, [⟨0,240⟩, ⟨240,264⟩, ⟨264,357⟩]⟩, ⟨279, [⟨0,240⟩, ⟨240,264⟩, ⟨264,353⟩]⟩,
    ⟨282, [⟨0,264⟩, ⟨264,349⟩]⟩, ⟨284, [⟨0,264⟩, ⟨264,345⟩]⟩,
    ⟨286, [⟨0,240⟩, ⟨240,288⟩, ⟨288,341⟩]⟩, ⟨288, [⟨0,240⟩, ⟨240,288⟩, ⟨288,337⟩]⟩,
    ⟨289, [⟨0,240⟩, ⟨240,288⟩, ⟨288,332⟩]⟩, ⟨291, [⟨0,240⟩, ⟨240,288⟩, ⟨288,327⟩]⟩,
    ⟨292, [⟨0,240⟩, ⟨240,288⟩, ⟨288,322⟩]⟩, ⟨293, [⟨0,276⟩, ⟨276,288⟩, ⟨288,315⟩]⟩,
    ⟨294, [⟨0,278⟩]⟩,
    ⟨294, [⟨0,276⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row124 : Segment quarter 124 0 512 149808 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment124_000 segment124_032) (Segment.join segment124_064 segment124_096)) (Segment.join (Segment.join segment124_128 segment124_160) (Segment.join segment124_192 segment124_224))) (Segment.join (Segment.join (Segment.join segment124_256 segment124_288) (Segment.join segment124_320 segment124_352)) (Segment.join (Segment.join segment124_384 segment124_416) (Segment.join segment124_448 segment124_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_000 : Segment quarter 125 0 32 19402 :=
  Segment.checked 0 32 19402 [
    ⟨295, [⟨0,274⟩]⟩, ⟨295, [⟨0,274⟩]⟩,
    ⟨295, [⟨0,273⟩]⟩, ⟨294, [⟨0,273⟩]⟩,
    ⟨293, [⟨0,273⟩]⟩, ⟨293, [⟨0,272⟩]⟩,
    ⟨292, [⟨0,272⟩]⟩, ⟨290, [⟨0,272⟩, ⟨299,312⟩]⟩,
    ⟨289, [⟨0,273⟩, ⟨289,320⟩]⟩, ⟨287, [⟨0,264⟩, ⟨264,277⟩, ⟨278,326⟩]⟩,
    ⟨285, [⟨0,264⟩, ⟨264,276⟩, ⟨276,331⟩]⟩, ⟨283, [⟨0,264⟩, ⟨264,288⟩, ⟨288,336⟩]⟩,
    ⟨281, [⟨0,264⟩, ⟨264,288⟩, ⟨288,340⟩]⟩, ⟨279, [⟨0,240⟩, ⟨240,264⟩, ⟨264,344⟩]⟩,
    ⟨276, [⟨0,240⟩, ⟨240,264⟩, ⟨264,349⟩]⟩, ⟨274, [⟨0,240⟩, ⟨240,264⟩, ⟨264,352⟩]⟩,
    ⟨271, [⟨0,240⟩, ⟨240,264⟩, ⟨264,356⟩]⟩, ⟨268, [⟨0,240⟩, ⟨240,264⟩, ⟨264,360⟩]⟩,
    ⟨264, [⟨0,240⟩, ⟨240,264⟩, ⟨264,364⟩]⟩, ⟨261, [⟨0,240⟩, ⟨240,264⟩, ⟨264,367⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,240⟩, ⟨240,288⟩, ⟨288,371⟩]⟩, ⟨254, [⟨0,216⟩, ⟨216,240⟩, ⟨240,374⟩]⟩,
    ⟨250, [⟨0,216⟩, ⟨216,240⟩, ⟨240,377⟩]⟩, ⟨245, [⟨0,216⟩, ⟨216,240⟩, ⟨240,381⟩]⟩,
    ⟨241, [⟨0,216⟩, ⟨216,228⟩, ⟨228,384⟩]⟩, ⟨236, [⟨0,216⟩, ⟨216,228⟩, ⟨228,387⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,216⟩, ⟨216,240⟩, ⟨240,390⟩]⟩, ⟨227, [⟨0,204⟩, ⟨204,216⟩, ⟨216,393⟩]⟩,
    ⟨222, [⟨0,204⟩, ⟨204,210⟩, ⟨210,216⟩, ⟨216,396⟩]⟩, ⟨217, [⟨0,198⟩, ⟨207,216⟩, ⟨216,399⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨207,401⟩]⟩,
    ⟨206, [⟨0,186⟩, ⟨204,404⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_032 : Segment quarter 125 32 64 14730 :=
  Segment.checked 32 64 14730 [
    ⟨200, [⟨0,181⟩, ⟨201,407⟩]⟩, ⟨194, [⟨0,176⟩, ⟨198,409⟩]⟩,
    ⟨188, [⟨0,171⟩, ⟨194,412⟩]⟩, ⟨181, [⟨0,166⟩, ⟨190,414⟩]⟩,
    ⟨175, [⟨0,161⟩, ⟨186,417⟩]⟩, ⟨168, [⟨0,156⟩, ⟨181,419⟩]⟩,
    ⟨161, [⟨0,150⟩, ⟨176,421⟩]⟩, ⟨154, [⟨0,145⟩, ⟨171,424⟩]⟩,
    ⟨146, [⟨0,139⟩, ⟨166,426⟩]⟩, ⟨138, [⟨0,134⟩, ⟨161,428⟩]⟩,
    ⟨130, [⟨0,128⟩, ⟨156,430⟩]⟩, ⟨122, [⟨0,121⟩, ⟨151,432⟩]⟩,
    ⟨113, [⟨0,114⟩, ⟨145,433⟩]⟩, ⟨104, [⟨0,106⟩, ⟨140,435⟩]⟩,
    ⟨94, [⟨0,97⟩, ⟨135,437⟩]⟩, ⟨83, [⟨0,86⟩, ⟨130,439⟩]⟩,
    ⟨71, [⟨0,75⟩, ⟨125,440⟩]⟩, ⟨57, [⟨0,60⟩, ⟨120,442⟩]⟩,
    ⟨39, [⟨0,40⟩, ⟨115,443⟩]⟩, ⟨0, [⟨111,444⟩]⟩,
    ⟨0, [⟨106,446⟩]⟩, ⟨0, [⟨102,447⟩]⟩,
    ⟨0, [⟨98,448⟩]⟩, ⟨0, [⟨93,449⟩]⟩,
    ⟨0, [⟨89,450⟩]⟩, ⟨0, [⟨85,451⟩]⟩,
    ⟨0, [⟨81,451⟩]⟩, ⟨0, [⟨77,452⟩]⟩,
    ⟨0, [⟨73,453⟩]⟩, ⟨0, [⟨70,453⟩]⟩,
    ⟨0, [⟨66,454⟩]⟩,
    ⟨0, [⟨62,454⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_064 : Segment quarter 125 64 96 14143 :=
  Segment.checked 64 96 14143 [
    ⟨0, [⟨59,455⟩]⟩, ⟨0, [⟨55,455⟩]⟩,
    ⟨0, [⟨52,455⟩]⟩, ⟨0, [⟨48,455⟩]⟩,
    ⟨0, [⟨45,455⟩]⟩, ⟨0, [⟨42,455⟩]⟩,
    ⟨0, [⟨39,455⟩]⟩, ⟨0, [⟨36,455⟩]⟩,
    ⟨0, [⟨33,454⟩]⟩, ⟨0, [⟨30,454⟩]⟩,
    ⟨0, [⟨27,453⟩]⟩, ⟨0, [⟨25,452⟩]⟩,
    ⟨0, [⟨22,452⟩]⟩, ⟨0, [⟨20,451⟩]⟩,
    ⟨0, [⟨18,450⟩]⟩, ⟨0, [⟨16,449⟩]⟩,
    ⟨0, [⟨14,448⟩]⟩, ⟨0, [⟨13,447⟩]⟩,
    ⟨0, [⟨11,446⟩]⟩, ⟨0, [⟨10,445⟩]⟩,
    ⟨0, [⟨10,443⟩]⟩, ⟨0, [⟨9,442⟩]⟩,
    ⟨0, [⟨9,440⟩]⟩, ⟨0, [⟨9,439⟩]⟩,
    ⟨30, [⟨9,437⟩]⟩, ⟨48, [⟨9,435⟩]⟩,
    ⟨62, [⟨8,433⟩]⟩, ⟨73, [⟨8,431⟩]⟩,
    ⟨83, [⟨7,429⟩]⟩, ⟨92, [⟨4,427⟩]⟩,
    ⟨100, [⟨0,425⟩]⟩,
    ⟨108, [⟨0,422⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_096 : Segment quarter 125 96 128 17518 :=
  Segment.checked 96 128 17518 [
    ⟨116, [⟨0,420⟩]⟩, ⟨122, [⟨0,417⟩]⟩,
    ⟨129, [⟨0,415⟩]⟩, ⟨135, [⟨0,412⟩]⟩,
    ⟨141, [⟨0,409⟩]⟩, ⟨147, [⟨0,406⟩]⟩,
    ⟨152, [⟨0,403⟩]⟩, ⟨157, [⟨0,400⟩]⟩,
    ⟨162, [⟨0,397⟩]⟩, ⟨166, [⟨0,394⟩]⟩,
    ⟨171, [⟨0,391⟩]⟩, ⟨175, [⟨0,387⟩]⟩,
    ⟨179, [⟨0,384⟩]⟩, ⟨182, [⟨0,380⟩]⟩,
    ⟨186, [⟨0,377⟩]⟩, ⟨189, [⟨0,373⟩]⟩,
    ⟨192, [⟨0,369⟩]⟩, ⟨195, [⟨0,365⟩]⟩,
    ⟨197, [⟨0,361⟩]⟩, ⟨199, [⟨0,357⟩]⟩,
    ⟨202, [⟨0,353⟩]⟩, ⟨203, [⟨0,348⟩]⟩,
    ⟨205, [⟨0,344⟩]⟩, ⟨206, [⟨0,339⟩]⟩,
    ⟨208, [⟨0,335⟩]⟩, ⟨208, [⟨0,330⟩]⟩,
    ⟨209, [⟨0,325⟩]⟩, ⟨210, [⟨0,320⟩]⟩,
    ⟨210, [⟨0,315⟩]⟩, ⟨209, [⟨0,310⟩]⟩,
    ⟨209, [⟨0,304⟩]⟩,
    ⟨208, [⟨0,299⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_128 : Segment quarter 125 128 160 9106 :=
  Segment.checked 128 160 9106 [
    ⟨207, [⟨0,293⟩]⟩, ⟨206, [⟨0,288⟩]⟩,
    ⟨204, [⟨0,282⟩]⟩, ⟨202, [⟨0,276⟩]⟩,
    ⟨200, [⟨0,269⟩]⟩, ⟨197, [⟨0,263⟩]⟩,
    ⟨194, [⟨0,257⟩]⟩, ⟨191, [⟨0,250⟩]⟩,
    ⟨188, [⟨0,243⟩]⟩, ⟨184, [⟨0,236⟩]⟩,
    ⟨180, [⟨0,229⟩]⟩, ⟨176, [⟨0,221⟩]⟩,
    ⟨171, [⟨0,213⟩]⟩, ⟨166, [⟨0,205⟩]⟩,
    ⟨160, [⟨0,196⟩]⟩, ⟨154, [⟨0,187⟩]⟩,
    ⟨147, [⟨0,178⟩]⟩, ⟨140, [⟨0,168⟩]⟩,
    ⟨132, [⟨0,158⟩]⟩, ⟨123, [⟨0,146⟩]⟩,
    ⟨114, [⟨0,134⟩]⟩, ⟨103, [⟨0,121⟩]⟩,
    ⟨91, [⟨0,106⟩]⟩, ⟨77, [⟨0,89⟩]⟩,
    ⟨59, [⟨0,67⟩]⟩, ⟨31, [⟨0,34⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_160 : Segment quarter 125 160 192 0 :=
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
theorem segment125_192 : Segment quarter 125 192 224 0 :=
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
theorem segment125_224 : Segment quarter 125 224 256 0 :=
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
theorem segment125_256 : Segment quarter 125 256 288 0 :=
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
theorem segment125_288 : Segment quarter 125 288 320 0 :=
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
theorem segment125_320 : Segment quarter 125 320 352 0 :=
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
theorem segment125_352 : Segment quarter 125 352 384 8162 :=
  Segment.checked 352 384 8162 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨31, [⟨0,34⟩]⟩, ⟨59, [⟨0,67⟩]⟩,
    ⟨77, [⟨0,89⟩]⟩, ⟨92, [⟨0,107⟩]⟩,
    ⟨104, [⟨0,122⟩]⟩, ⟨115, [⟨0,135⟩]⟩,
    ⟨124, [⟨0,147⟩]⟩, ⟨133, [⟨0,158⟩]⟩,
    ⟨141, [⟨0,169⟩]⟩, ⟨148, [⟨0,179⟩]⟩,
    ⟨155, [⟨0,188⟩]⟩, ⟨161, [⟨0,197⟩]⟩,
    ⟨167, [⟨0,206⟩]⟩, ⟨172, [⟨0,214⟩]⟩,
    ⟨177, [⟨0,222⟩]⟩, ⟨182, [⟨0,229⟩]⟩,
    ⟨186, [⟨0,237⟩]⟩, ⟨190, [⟨0,244⟩]⟩,
    ⟨193, [⟨0,251⟩]⟩, ⟨196, [⟨0,258⟩]⟩,
    ⟨199, [⟨0,264⟩]⟩, ⟨202, [⟨0,271⟩]⟩,
    ⟨204, [⟨0,277⟩]⟩,
    ⟨206, [⟨0,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_384 : Segment quarter 125 384 416 17644 :=
  Segment.checked 384 416 17644 [
    ⟨208, [⟨0,289⟩]⟩, ⟨210, [⟨0,294⟩]⟩,
    ⟨211, [⟨0,300⟩]⟩, ⟨212, [⟨0,306⟩]⟩,
    ⟨212, [⟨0,311⟩]⟩, ⟨213, [⟨0,316⟩]⟩,
    ⟨213, [⟨0,321⟩]⟩, ⟨213, [⟨0,326⟩]⟩,
    ⟨212, [⟨0,331⟩]⟩, ⟨211, [⟨0,336⟩]⟩,
    ⟨210, [⟨0,341⟩]⟩, ⟨209, [⟨0,345⟩]⟩,
    ⟨207, [⟨0,350⟩]⟩, ⟨206, [⟨0,354⟩]⟩,
    ⟨204, [⟨0,359⟩]⟩, ⟨202, [⟨0,363⟩]⟩,
    ⟨199, [⟨0,367⟩]⟩, ⟨197, [⟨0,371⟩]⟩,
    ⟨194, [⟨0,375⟩]⟩, ⟨191, [⟨0,378⟩]⟩,
    ⟨188, [⟨0,382⟩]⟩, ⟨184, [⟨0,386⟩]⟩,
    ⟨180, [⟨0,389⟩]⟩, ⟨176, [⟨0,393⟩]⟩,
    ⟨172, [⟨0,396⟩]⟩, ⟨168, [⟨0,399⟩]⟩,
    ⟨163, [⟨0,403⟩]⟩, ⟨159, [⟨0,406⟩]⟩,
    ⟨153, [⟨0,409⟩]⟩, ⟨148, [⟨0,412⟩]⟩,
    ⟨143, [⟨0,414⟩]⟩,
    ⟨137, [⟨0,417⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_416 : Segment quarter 125 416 448 14750 :=
  Segment.checked 416 448 14750 [
    ⟨131, [⟨0,420⟩]⟩, ⟨124, [⟨0,422⟩]⟩,
    ⟨117, [⟨0,425⟩]⟩, ⟨110, [⟨0,427⟩]⟩,
    ⟨102, [⟨0,429⟩]⟩, ⟨94, [⟨3,432⟩]⟩,
    ⟨86, [⟨6,434⟩]⟩, ⟨76, [⟨8,436⟩]⟩,
    ⟨65, [⟨8,438⟩]⟩, ⟨53, [⟨9,440⟩]⟩,
    ⟨36, [⟨9,442⟩]⟩, ⟨0, [⟨9,443⟩]⟩,
    ⟨0, [⟨9,445⟩]⟩, ⟨0, [⟨9,446⟩]⟩,
    ⟨0, [⟨10,448⟩]⟩, ⟨0, [⟨10,449⟩]⟩,
    ⟨0, [⟨11,450⟩]⟩, ⟨0, [⟨12,452⟩]⟩,
    ⟨0, [⟨14,453⟩]⟩, ⟨0, [⟨16,454⟩]⟩,
    ⟨0, [⟨17,455⟩]⟩, ⟨0, [⟨20,455⟩]⟩,
    ⟨0, [⟨22,456⟩]⟩, ⟨0, [⟨24,457⟩]⟩,
    ⟨0, [⟨27,458⟩]⟩, ⟨0, [⟨30,458⟩]⟩,
    ⟨0, [⟨32,459⟩]⟩, ⟨0, [⟨35,459⟩]⟩,
    ⟨0, [⟨38,459⟩]⟩, ⟨0, [⟨41,459⟩]⟩,
    ⟨0, [⟨45,459⟩]⟩,
    ⟨0, [⟨48,459⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_448 : Segment quarter 125 448 480 14586 :=
  Segment.checked 448 480 14586 [
    ⟨0, [⟨51,459⟩]⟩, ⟨0, [⟨55,459⟩]⟩,
    ⟨0, [⟨58,459⟩]⟩, ⟨0, [⟨62,459⟩]⟩,
    ⟨0, [⟨65,458⟩]⟩, ⟨0, [⟨69,458⟩]⟩,
    ⟨0, [⟨73,457⟩]⟩, ⟨0, [⟨77,456⟩]⟩,
    ⟨0, [⟨81,456⟩]⟩, ⟨0, [⟨85,455⟩]⟩,
    ⟨0, [⟨89,454⟩]⟩, ⟨0, [⟨93,453⟩]⟩,
    ⟨0, [⟨98,452⟩]⟩, ⟨0, [⟨102,451⟩]⟩,
    ⟨0, [⟨107,450⟩]⟩, ⟨39, [⟨0,38⟩, ⟨111,448⟩]⟩,
    ⟨56, [⟨0,58⟩, ⟨116,447⟩]⟩, ⟨70, [⟨0,73⟩, ⟨121,446⟩]⟩,
    ⟨82, [⟨0,84⟩, ⟨126,444⟩]⟩, ⟨92, [⟨0,94⟩, ⟨131,443⟩]⟩,
    ⟨102, [⟨0,103⟩, ⟨136,441⟩]⟩, ⟨112, [⟨0,111⟩, ⟨142,439⟩]⟩,
    ⟨120, [⟨0,118⟩, ⟨147,437⟩]⟩, ⟨129, [⟨0,124⟩, ⟨152,436⟩]⟩,
    ⟨137, [⟨0,130⟩, ⟨158,434⟩]⟩, ⟨145, [⟨0,136⟩, ⟨163,432⟩]⟩,
    ⟨152, [⟨0,142⟩, ⟨168,430⟩]⟩, ⟨159, [⟨0,147⟩, ⟨172,428⟩]⟩,
    ⟨166, [⟨0,152⟩, ⟨177,425⟩]⟩, ⟨173, [⟨0,157⟩, ⟨181,423⟩]⟩,
    ⟨180, [⟨0,163⟩, ⟨185,421⟩]⟩,
    ⟨186, [⟨0,168⟩, ⟨189,418⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment125_480 : Segment quarter 125 480 512 19814 :=
  Segment.checked 480 512 19814 [
    ⟨192, [⟨0,173⟩, ⟨192,416⟩]⟩, ⟨198, [⟨0,179⟩, ⟨195,413⟩]⟩,
    ⟨204, [⟨0,185⟩, ⟨195,216⟩, ⟨216,411⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,198⟩, ⟨198,216⟩, ⟨216,408⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,204⟩, ⟨204,406⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,204⟩, ⟨204,216⟩, ⟨216,403⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,216⟩, ⟨216,400⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,216⟩, ⟨216,397⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,216⟩, ⟨216,240⟩, ⟨240,394⟩]⟩, ⟨240, [⟨0,216⟩, ⟨216,240⟩, ⟨240,391⟩]⟩,
    ⟨244, [⟨0,216⟩, ⟨216,240⟩, ⟨240,388⟩]⟩, ⟨248, [⟨0,216⟩, ⟨216,240⟩, ⟨240,385⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,240⟩, ⟨240,382⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,378⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,375⟩]⟩, ⟨263, [⟨0,240⟩, ⟨240,288⟩, ⟨288,372⟩]⟩,
    ⟨267, [⟨0,240⟩, ⟨240,288⟩, ⟨288,368⟩]⟩, ⟨270, [⟨0,240⟩, ⟨240,288⟩, ⟨288,365⟩]⟩,
    ⟨273, [⟨0,240⟩, ⟨240,264⟩, ⟨264,361⟩]⟩, ⟨276, [⟨0,240⟩, ⟨240,264⟩, ⟨264,357⟩]⟩,
    ⟨278, [⟨0,240⟩, ⟨240,264⟩, ⟨264,353⟩]⟩, ⟨281, [⟨0,240⟩, ⟨240,264⟩, ⟨264,350⟩]⟩,
    ⟨283, [⟨0,264⟩, ⟨264,346⟩]⟩, ⟨285, [⟨0,264⟩, ⟨264,288⟩, ⟨288,341⟩]⟩,
    ⟨287, [⟨0,264⟩, ⟨264,288⟩, ⟨288,337⟩]⟩, ⟨288, [⟨0,240⟩, ⟨240,288⟩, ⟨288,333⟩]⟩,
    ⟨290, [⟨0,240⟩, ⟨240,288⟩, ⟨288,328⟩]⟩, ⟨291, [⟨0,264⟩, ⟨264,288⟩, ⟨288,323⟩]⟩,
    ⟨292, [⟨0,276⟩, ⟨276,282⟩, ⟨282,288⟩, ⟨288,316⟩]⟩, ⟨293, [⟨0,277⟩]⟩,
    ⟨294, [⟨0,276⟩]⟩,
    ⟨294, [⟨0,275⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row125 : Segment quarter 125 0 512 149855 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment125_000 segment125_032) (Segment.join segment125_064 segment125_096)) (Segment.join (Segment.join segment125_128 segment125_160) (Segment.join segment125_192 segment125_224))) (Segment.join (Segment.join (Segment.join segment125_256 segment125_288) (Segment.join segment125_320 segment125_352)) (Segment.join (Segment.join segment125_384 segment125_416) (Segment.join segment125_448 segment125_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_000 : Segment quarter 126 0 32 19489 :=
  Segment.checked 0 32 19489 [
    ⟨295, [⟨0,274⟩]⟩, ⟨295, [⟨0,274⟩]⟩,
    ⟨294, [⟨0,273⟩]⟩, ⟨294, [⟨0,273⟩]⟩,
    ⟨293, [⟨0,273⟩]⟩, ⟨292, [⟨0,273⟩]⟩,
    ⟨291, [⟨0,273⟩, ⟨300,311⟩]⟩, ⟨290, [⟨0,274⟩, ⟨289,320⟩]⟩,
    ⟨288, [⟨0,264⟩, ⟨264,276⟩, ⟨276,288⟩, ⟨288,326⟩]⟩, ⟨286, [⟨0,264⟩, ⟨264,276⟩, ⟨276,331⟩]⟩,
    ⟨285, [⟨0,264⟩, ⟨264,288⟩, ⟨288,335⟩]⟩, ⟨283, [⟨0,264⟩, ⟨264,288⟩, ⟨288,340⟩]⟩,
    ⟨280, [⟨0,240⟩, ⟨240,264⟩, ⟨264,344⟩]⟩, ⟨278, [⟨0,240⟩, ⟨240,264⟩, ⟨264,348⟩]⟩,
    ⟨275, [⟨0,240⟩, ⟨240,264⟩, ⟨264,352⟩]⟩, ⟨272, [⟨0,240⟩, ⟨240,264⟩, ⟨264,356⟩]⟩,
    ⟨269, [⟨0,240⟩, ⟨240,264⟩, ⟨264,359⟩]⟩, ⟨266, [⟨0,240⟩, ⟨240,264⟩, ⟨264,363⟩]⟩,
    ⟨263, [⟨0,240⟩, ⟨240,264⟩, ⟨264,367⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,240⟩, ⟨240,288⟩, ⟨288,370⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,374⟩]⟩, ⟨252, [⟨0,216⟩, ⟨216,240⟩, ⟨240,377⟩]⟩,
    ⟨248, [⟨0,216⟩, ⟨216,240⟩, ⟨240,380⟩]⟩, ⟨243, [⟨0,216⟩, ⟨216,240⟩, ⟨240,383⟩]⟩,
    ⟨239, [⟨0,216⟩, ⟨216,240⟩, ⟨240,387⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,216⟩, ⟨216,240⟩, ⟨240,390⟩]⟩,
    ⟨230, [⟨0,204⟩, ⟨204,216⟩, ⟨216,240⟩, ⟨240,393⟩]⟩, ⟨225, [⟨0,204⟩, ⟨204,216⟩, ⟨216,396⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,204⟩, ⟨204,210⟩, ⟨210,398⟩]⟩, ⟨214, [⟨0,196⟩, ⟨204,210⟩, ⟨210,401⟩]⟩,
    ⟨209, [⟨0,189⟩, ⟨204,404⟩]⟩,
    ⟨203, [⟨0,184⟩, ⟨202,407⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_032 : Segment quarter 126 32 64 14712 :=
  Segment.checked 32 64 14712 [
    ⟨197, [⟨0,179⟩, ⟨199,409⟩]⟩, ⟨191, [⟨0,173⟩, ⟨195,412⟩]⟩,
    ⟨185, [⟨0,168⟩, ⟨191,414⟩]⟩, ⟨178, [⟨0,163⟩, ⟨187,417⟩]⟩,
    ⟨172, [⟨0,158⟩, ⟨183,419⟩]⟩, ⟨165, [⟨0,153⟩, ⟨178,421⟩]⟩,
    ⟨158, [⟨0,148⟩, ⟨174,424⟩]⟩, ⟨150, [⟨0,142⟩, ⟨169,426⟩]⟩,
    ⟨143, [⟨0,137⟩, ⟨164,428⟩]⟩, ⟨135, [⟨0,131⟩, ⟨158,430⟩]⟩,
    ⟨127, [⟨0,124⟩, ⟨153,432⟩]⟩, ⟨118, [⟨0,118⟩, ⟨148,434⟩]⟩,
    ⟨109, [⟨0,110⟩, ⟨142,435⟩]⟩, ⟨99, [⟨0,102⟩, ⟨137,437⟩]⟩,
    ⟨89, [⟨0,92⟩, ⟨132,439⟩]⟩, ⟨78, [⟨0,82⟩, ⟨127,440⟩]⟩,
    ⟨65, [⟨0,69⟩, ⟨122,442⟩]⟩, ⟨50, [⟨0,53⟩, ⟨117,443⟩]⟩,
    ⟨30, [⟨0,28⟩, ⟨113,445⟩]⟩, ⟨0, [⟨108,446⟩]⟩,
    ⟨0, [⟨104,447⟩]⟩, ⟨0, [⟨99,448⟩]⟩,
    ⟨0, [⟨95,449⟩]⟩, ⟨0, [⟨91,450⟩]⟩,
    ⟨0, [⟨87,451⟩]⟩, ⟨0, [⟨83,452⟩]⟩,
    ⟨0, [⟨79,453⟩]⟩, ⟨0, [⟨75,453⟩]⟩,
    ⟨0, [⟨71,454⟩]⟩, ⟨0, [⟨67,455⟩]⟩,
    ⟨0, [⟨64,455⟩]⟩,
    ⟨0, [⟨60,455⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_064 : Segment quarter 126 64 96 14269 :=
  Segment.checked 64 96 14269 [
    ⟨0, [⟨56,456⟩]⟩, ⟨0, [⟨53,456⟩]⟩,
    ⟨0, [⟨50,456⟩]⟩, ⟨0, [⟨46,456⟩]⟩,
    ⟨0, [⟨43,456⟩]⟩, ⟨0, [⟨40,456⟩]⟩,
    ⟨0, [⟨37,456⟩]⟩, ⟨0, [⟨34,455⟩]⟩,
    ⟨0, [⟨31,455⟩]⟩, ⟨0, [⟨28,454⟩]⟩,
    ⟨0, [⟨26,454⟩]⟩, ⟨0, [⟨23,453⟩]⟩,
    ⟨0, [⟨21,452⟩]⟩, ⟨0, [⟨19,451⟩]⟩,
    ⟨0, [⟨17,450⟩]⟩, ⟨0, [⟨15,449⟩]⟩,
    ⟨0, [⟨13,448⟩]⟩, ⟨0, [⟨12,447⟩]⟩,
    ⟨0, [⟨11,446⟩]⟩, ⟨0, [⟨10,445⟩]⟩,
    ⟨0, [⟨9,443⟩]⟩, ⟨0, [⟨9,442⟩]⟩,
    ⟨0, [⟨9,440⟩]⟩, ⟨20, [⟨9,438⟩]⟩,
    ⟨43, [⟨9,437⟩]⟩, ⟨58, [⟨8,435⟩]⟩,
    ⟨69, [⟨8,433⟩]⟩, ⟨80, [⟨7,431⟩]⟩,
    ⟨89, [⟨5,429⟩]⟩, ⟨98, [⟨0,426⟩]⟩,
    ⟨106, [⟨0,424⟩]⟩,
    ⟨113, [⟨0,422⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_096 : Segment quarter 126 96 128 17548 :=
  Segment.checked 96 128 17548 [
    ⟨120, [⟨0,419⟩]⟩, ⟨127, [⟨0,417⟩]⟩,
    ⟨133, [⟨0,414⟩]⟩, ⟨139, [⟨0,411⟩]⟩,
    ⟨145, [⟨0,409⟩]⟩, ⟨150, [⟨0,406⟩]⟩,
    ⟨155, [⟨0,403⟩]⟩, ⟨160, [⟨0,400⟩]⟩,
    ⟨165, [⟨0,396⟩]⟩, ⟨169, [⟨0,393⟩]⟩,
    ⟨174, [⟨0,390⟩]⟩, ⟨178, [⟨0,386⟩]⟩,
    ⟨181, [⟨0,383⟩]⟩, ⟨185, [⟨0,379⟩]⟩,
    ⟨188, [⟨0,375⟩]⟩, ⟨191, [⟨0,372⟩]⟩,
    ⟨194, [⟨0,368⟩]⟩, ⟨197, [⟨0,364⟩]⟩,
    ⟨199, [⟨0,360⟩]⟩, ⟨201, [⟨0,355⟩]⟩,
    ⟨203, [⟨0,351⟩]⟩, ⟨205, [⟨0,347⟩]⟩,
    ⟨206, [⟨0,342⟩]⟩, ⟨208, [⟨0,338⟩]⟩,
    ⟨209, [⟨0,333⟩]⟩, ⟨209, [⟨0,328⟩]⟩,
    ⟨210, [⟨0,323⟩]⟩, ⟨210, [⟨0,318⟩]⟩,
    ⟨210, [⟨0,313⟩]⟩, ⟨210, [⟨0,308⟩]⟩,
    ⟨209, [⟨0,302⟩]⟩,
    ⟨208, [⟨0,297⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_128 : Segment quarter 126 128 160 8887 :=
  Segment.checked 128 160 8887 [
    ⟨207, [⟨0,291⟩]⟩, ⟨206, [⟨0,285⟩]⟩,
    ⟨204, [⟨0,280⟩]⟩, ⟨202, [⟨0,273⟩]⟩,
    ⟨199, [⟨0,267⟩]⟩, ⟨197, [⟨0,261⟩]⟩,
    ⟨194, [⟨0,254⟩]⟩, ⟨190, [⟨0,247⟩]⟩,
    ⟨187, [⟨0,240⟩]⟩, ⟨183, [⟨0,233⟩]⟩,
    ⟨179, [⟨0,226⟩]⟩, ⟨174, [⟨0,218⟩]⟩,
    ⟨169, [⟨0,210⟩]⟩, ⟨164, [⟨0,202⟩]⟩,
    ⟨158, [⟨0,193⟩]⟩, ⟨151, [⟨0,184⟩]⟩,
    ⟨145, [⟨0,174⟩]⟩, ⟨137, [⟨0,164⟩]⟩,
    ⟨129, [⟨0,153⟩]⟩, ⟨120, [⟨0,142⟩]⟩,
    ⟨110, [⟨0,129⟩]⟩, ⟨99, [⟨0,115⟩]⟩,
    ⟨86, [⟨0,100⟩]⟩, ⟨70, [⟨0,81⟩]⟩,
    ⟨49, [⟨0,56⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_160 : Segment quarter 126 160 192 0 :=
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
theorem segment126_192 : Segment quarter 126 192 224 0 :=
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
theorem segment126_224 : Segment quarter 126 224 256 0 :=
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
theorem segment126_256 : Segment quarter 126 256 288 0 :=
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
theorem segment126_288 : Segment quarter 126 288 320 0 :=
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
theorem segment126_320 : Segment quarter 126 320 352 0 :=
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
theorem segment126_352 : Segment quarter 126 352 384 8334 :=
  Segment.checked 352 384 8334 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨44, [⟨0,50⟩]⟩, ⟨67, [⟨0,77⟩]⟩,
    ⟨83, [⟨0,96⟩]⟩, ⟨97, [⟨0,113⟩]⟩,
    ⟨108, [⟨0,127⟩]⟩, ⟨118, [⟨0,140⟩]⟩,
    ⟨128, [⟨0,152⟩]⟩, ⟨136, [⟨0,162⟩]⟩,
    ⟨144, [⟨0,173⟩]⟩, ⟨151, [⟨0,182⟩]⟩,
    ⟨157, [⟨0,192⟩]⟩, ⟨163, [⟨0,200⟩]⟩,
    ⟨169, [⟨0,209⟩]⟩, ⟨174, [⟨0,217⟩]⟩,
    ⟨179, [⟨0,225⟩]⟩, ⟨183, [⟨0,232⟩]⟩,
    ⟨187, [⟨0,239⟩]⟩, ⟨191, [⟨0,247⟩]⟩,
    ⟨194, [⟨0,253⟩]⟩, ⟨197, [⟨0,260⟩]⟩,
    ⟨200, [⟨0,267⟩]⟩, ⟨202, [⟨0,273⟩]⟩,
    ⟨205, [⟨0,279⟩]⟩,
    ⟨207, [⟨0,285⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_384 : Segment quarter 126 384 416 17627 :=
  Segment.checked 384 416 17627 [
    ⟨208, [⟨0,291⟩]⟩, ⟨210, [⟨0,297⟩]⟩,
    ⟨211, [⟨0,302⟩]⟩, ⟨211, [⟨0,308⟩]⟩,
    ⟨212, [⟨0,313⟩]⟩, ⟨212, [⟨0,318⟩]⟩,
    ⟨212, [⟨0,323⟩]⟩, ⟨212, [⟨0,328⟩]⟩,
    ⟨211, [⟨0,333⟩]⟩, ⟨210, [⟨0,338⟩]⟩,
    ⟨209, [⟨0,342⟩]⟩, ⟨208, [⟨0,347⟩]⟩,
    ⟨206, [⟨0,351⟩]⟩, ⟨204, [⟨0,356⟩]⟩,
    ⟨202, [⟨0,360⟩]⟩, ⟨200, [⟨0,364⟩]⟩,
    ⟨197, [⟨0,368⟩]⟩, ⟨195, [⟨0,372⟩]⟩,
    ⟨192, [⟨0,376⟩]⟩, ⟨189, [⟨0,380⟩]⟩,
    ⟨185, [⟨0,383⟩]⟩, ⟨182, [⟨0,387⟩]⟩,
    ⟨178, [⟨0,390⟩]⟩, ⟨174, [⟨0,394⟩]⟩,
    ⟨169, [⟨0,397⟩]⟩, ⟨165, [⟨0,400⟩]⟩,
    ⟨160, [⟨0,403⟩]⟩, ⟨155, [⟨0,406⟩]⟩,
    ⟨150, [⟨0,409⟩]⟩, ⟨145, [⟨0,412⟩]⟩,
    ⟨139, [⟨0,415⟩]⟩,
    ⟨133, [⟨0,418⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_416 : Segment quarter 126 416 448 14637 :=
  Segment.checked 416 448 14637 [
    ⟨126, [⟨0,420⟩]⟩, ⟨120, [⟨0,423⟩]⟩,
    ⟨113, [⟨0,425⟩]⟩, ⟨105, [⟨0,428⟩]⟩,
    ⟨97, [⟨0,430⟩]⟩, ⟨89, [⟨5,432⟩]⟩,
    ⟨79, [⟨7,434⟩]⟩, ⟨69, [⟨8,436⟩]⟩,
    ⟨57, [⟨9,438⟩]⟩, ⟨43, [⟨9,440⟩]⟩,
    ⟨20, [⟨9,442⟩]⟩, ⟨0, [⟨9,443⟩]⟩,
    ⟨0, [⟨9,445⟩]⟩, ⟨0, [⟨9,446⟩]⟩,
    ⟨0, [⟨10,448⟩]⟩, ⟨0, [⟨11,449⟩]⟩,
    ⟨0, [⟨12,450⟩]⟩, ⟨0, [⟨13,451⟩]⟩,
    ⟨0, [⟨15,452⟩]⟩, ⟨0, [⟨17,453⟩]⟩,
    ⟨0, [⟨19,454⟩]⟩, ⟨0, [⟨21,455⟩]⟩,
    ⟨0, [⟨23,456⟩]⟩, ⟨0, [⟨26,456⟩]⟩,
    ⟨0, [⟨29,457⟩]⟩, ⟨0, [⟨31,457⟩]⟩,
    ⟨0, [⟨34,458⟩]⟩, ⟨0, [⟨37,458⟩]⟩,
    ⟨0, [⟨40,458⟩]⟩, ⟨0, [⟨43,459⟩]⟩,
    ⟨0, [⟨47,459⟩]⟩,
    ⟨0, [⟨50,459⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_448 : Segment quarter 126 448 480 14622 :=
  Segment.checked 448 480 14622 [
    ⟨0, [⟨53,458⟩]⟩, ⟨0, [⟨57,458⟩]⟩,
    ⟨0, [⟨60,458⟩]⟩, ⟨0, [⟨64,457⟩]⟩,
    ⟨0, [⟨68,457⟩]⟩, ⟨0, [⟨72,456⟩]⟩,
    ⟨0, [⟨75,456⟩]⟩, ⟨0, [⟨79,455⟩]⟩,
    ⟨0, [⟨83,454⟩]⟩, ⟨0, [⟨87,453⟩]⟩,
    ⟨0, [⟨92,453⟩]⟩, ⟨0, [⟨96,452⟩]⟩,
    ⟨0, [⟨100,450⟩]⟩, ⟨0, [⟨105,449⟩]⟩,
    ⟨24, [⟨0,18⟩, ⟨109,448⟩]⟩, ⟨47, [⟨0,48⟩, ⟨114,447⟩]⟩,
    ⟨62, [⟨0,65⟩, ⟨119,445⟩]⟩, ⟨75, [⟨0,78⟩, ⟨124,444⟩]⟩,
    ⟨86, [⟨0,89⟩, ⟨129,442⟩]⟩, ⟨97, [⟨0,98⟩, ⟨134,441⟩]⟩,
    ⟨106, [⟨0,107⟩, ⟨139,439⟩]⟩, ⟨115, [⟨0,114⟩, ⟨145,437⟩]⟩,
    ⟨124, [⟨0,121⟩, ⟨150,436⟩]⟩, ⟨132, [⟨0,127⟩, ⟨155,434⟩]⟩,
    ⟨140, [⟨0,133⟩, ⟨160,432⟩]⟩, ⟨148, [⟨0,139⟩, ⟨166,430⟩]⟩,
    ⟨155, [⟨0,144⟩, ⟨170,428⟩]⟩, ⟨162, [⟨0,150⟩, ⟨175,425⟩]⟩,
    ⟨169, [⟨0,155⟩, ⟨180,423⟩]⟩, ⟨176, [⟨0,160⟩, ⟨184,421⟩]⟩,
    ⟨183, [⟨0,165⟩, ⟨188,419⟩]⟩,
    ⟨189, [⟨0,171⟩, ⟨191,416⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment126_480 : Segment quarter 126 480 512 19725 :=
  Segment.checked 480 512 19725 [
    ⟨195, [⟨0,176⟩, ⟨195,414⟩]⟩, ⟨201, [⟨0,182⟩, ⟨197,411⟩]⟩,
    ⟨207, [⟨0,188⟩, ⟨197,204⟩, ⟨204,409⟩]⟩, ⟨212, [⟨0,192⟩, ⟨192,198⟩, ⟨198,204⟩, ⟨204,406⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,204⟩, ⟨204,216⟩, ⟨216,403⟩]⟩, ⟨223, [⟨0,204⟩, ⟨204,216⟩, ⟨216,400⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,216⟩, ⟨216,397⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,216⟩, ⟨216,288⟩, ⟨288,394⟩]⟩,
    ⟨237, [⟨0,216⟩, ⟨216,240⟩, ⟨240,391⟩]⟩, ⟨242, [⟨0,216⟩, ⟨216,240⟩, ⟨240,388⟩]⟩,
    ⟨246, [⟨0,216⟩, ⟨216,240⟩, ⟨240,385⟩]⟩, ⟨250, [⟨0,216⟩, ⟨216,240⟩, ⟨240,382⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,240⟩, ⟨240,379⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,375⟩]⟩,
    ⟨261, [⟨0,240⟩, ⟨240,288⟩, ⟨288,372⟩]⟩, ⟨265, [⟨0,240⟩, ⟨240,288⟩, ⟨288,369⟩]⟩,
    ⟨268, [⟨0,240⟩, ⟨240,264⟩, ⟨264,365⟩]⟩, ⟨271, [⟨0,240⟩, ⟨240,264⟩, ⟨264,362⟩]⟩,
    ⟨274, [⟨0,240⟩, ⟨240,264⟩, ⟨264,358⟩]⟩, ⟨277, [⟨0,240⟩, ⟨240,264⟩, ⟨264,354⟩]⟩,
    ⟨279, [⟨0,240⟩, ⟨240,264⟩, ⟨264,350⟩]⟩, ⟨282, [⟨0,264⟩, ⟨264,346⟩]⟩,
    ⟨284, [⟨0,264⟩, ⟨264,288⟩, ⟨288,342⟩]⟩, ⟨286, [⟨0,264⟩, ⟨264,288⟩, ⟨288,338⟩]⟩,
    ⟨287, [⟨0,264⟩, ⟨264,288⟩, ⟨288,333⟩]⟩, ⟨289, [⟨0,264⟩, ⟨264,288⟩, ⟨288,329⟩]⟩,
    ⟨290, [⟨0,264⟩, ⟨264,288⟩, ⟨288,323⟩]⟩, ⟨292, [⟨0,280⟩, ⟨287,317⟩]⟩,
    ⟨293, [⟨0,276⟩]⟩, ⟨294, [⟨0,275⟩]⟩,
    ⟨294, [⟨0,274⟩]⟩,
    ⟨295, [⟨0,274⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row126 : Segment quarter 126 0 512 149850 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment126_000 segment126_032) (Segment.join segment126_064 segment126_096)) (Segment.join (Segment.join segment126_128 segment126_160) (Segment.join segment126_192 segment126_224))) (Segment.join (Segment.join (Segment.join segment126_256 segment126_288) (Segment.join segment126_320 segment126_352)) (Segment.join (Segment.join segment126_384 segment126_416) (Segment.join segment126_448 segment126_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_000 : Segment quarter 127 0 32 19568 :=
  Segment.checked 0 32 19568 [
    ⟨295, [⟨0,274⟩]⟩, ⟨295, [⟨0,274⟩]⟩,
    ⟨294, [⟨0,274⟩]⟩, ⟨294, [⟨0,274⟩]⟩,
    ⟨293, [⟨0,274⟩]⟩, ⟨292, [⟨0,274⟩, ⟨301,309⟩]⟩,
    ⟨290, [⟨0,276⟩, ⟨289,319⟩]⟩, ⟨289, [⟨0,264⟩, ⟨264,276⟩, ⟨276,288⟩, ⟨288,325⟩]⟩,
    ⟨287, [⟨0,264⟩, ⟨264,288⟩, ⟨288,330⟩]⟩, ⟨286, [⟨0,264⟩, ⟨264,288⟩, ⟨288,335⟩]⟩,
    ⟨284, [⟨0,264⟩, ⟨264,288⟩, ⟨288,339⟩]⟩, ⟨281, [⟨0,264⟩, ⟨264,336⟩, ⟨336,343⟩]⟩,
    ⟨279, [⟨0,240⟩, ⟨240,264⟩, ⟨264,347⟩]⟩, ⟨277, [⟨0,240⟩, ⟨240,264⟩, ⟨264,351⟩]⟩,
    ⟨274, [⟨0,240⟩, ⟨240,264⟩, ⟨264,355⟩]⟩, ⟨271, [⟨0,240⟩, ⟨240,264⟩, ⟨264,359⟩]⟩,
    ⟨268, [⟨0,240⟩, ⟨240,264⟩, ⟨264,363⟩]⟩, ⟨265, [⟨0,240⟩, ⟨240,264⟩, ⟨264,366⟩]⟩,
    ⟨261, [⟨0,240⟩, ⟨240,288⟩, ⟨288,370⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,240⟩, ⟨240,373⟩]⟩,
    ⟨254, [⟨0,216⟩, ⟨216,240⟩, ⟨240,376⟩]⟩, ⟨250, [⟨0,216⟩, ⟨216,240⟩, ⟨240,380⟩]⟩,
    ⟨246, [⟨0,216⟩, ⟨216,240⟩, ⟨240,383⟩]⟩, ⟨241, [⟨0,216⟩, ⟨216,240⟩, ⟨240,386⟩]⟩,
    ⟨237, [⟨0,216⟩, ⟨216,240⟩, ⟨240,389⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,216⟩, ⟨216,240⟩, ⟨240,392⟩]⟩,
    ⟨227, [⟨0,204⟩, ⟨204,216⟩, ⟨216,395⟩]⟩, ⟨222, [⟨0,204⟩, ⟨204,216⟩, ⟨216,398⟩]⟩,
    ⟨217, [⟨0,198⟩, ⟨198,204⟩, ⟨204,216⟩, ⟨216,401⟩]⟩, ⟨212, [⟨0,193⟩, ⟨202,216⟩, ⟨216,404⟩]⟩,
    ⟨206, [⟨0,187⟩, ⟨202,406⟩]⟩,
    ⟨200, [⟨0,181⟩, ⟨199,409⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_032 : Segment quarter 127 32 64 14669 :=
  Segment.checked 32 64 14669 [
    ⟨194, [⟨0,176⟩, ⟨196,412⟩]⟩, ⟨188, [⟨0,171⟩, ⟨193,414⟩]⟩,
    ⟨182, [⟨0,166⟩, ⟨189,417⟩]⟩, ⟨175, [⟨0,160⟩, ⟨185,419⟩]⟩,
    ⟨169, [⟨0,155⟩, ⟨180,421⟩]⟩, ⟨162, [⟨0,150⟩, ⟨176,423⟩]⟩,
    ⟨154, [⟨0,145⟩, ⟨171,426⟩]⟩, ⟨147, [⟨0,139⟩, ⟨166,428⟩]⟩,
    ⟨139, [⟨0,134⟩, ⟨161,430⟩]⟩, ⟨131, [⟨0,128⟩, ⟨156,432⟩]⟩,
    ⟨123, [⟨0,121⟩, ⟨150,434⟩]⟩, ⟨114, [⟨0,114⟩, ⟨145,435⟩]⟩,
    ⟨105, [⟨0,106⟩, ⟨140,437⟩]⟩, ⟨95, [⟨0,98⟩, ⟨134,439⟩]⟩,
    ⟨85, [⟨0,88⟩, ⟨129,440⟩]⟩, ⟨73, [⟨0,76⟩, ⟨124,442⟩]⟩,
    ⟨60, [⟨0,62⟩, ⟨119,443⟩]⟩, ⟨43, [⟨0,44⟩, ⟨115,445⟩]⟩,
    ⟨16, [⟨110,446⟩]⟩, ⟨0, [⟨105,447⟩]⟩,
    ⟨0, [⟨101,449⟩]⟩, ⟨0, [⟨97,450⟩]⟩,
    ⟨0, [⟨93,451⟩]⟩, ⟨0, [⟨88,452⟩]⟩,
    ⟨0, [⟨84,453⟩]⟩, ⟨0, [⟨80,453⟩]⟩,
    ⟨0, [⟨76,454⟩]⟩, ⟨0, [⟨73,455⟩]⟩,
    ⟨0, [⟨69,455⟩]⟩, ⟨0, [⟨65,456⟩]⟩,
    ⟨0, [⟨61,456⟩]⟩,
    ⟨0, [⟨58,456⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_064 : Segment quarter 127 64 96 14384 :=
  Segment.checked 64 96 14384 [
    ⟨0, [⟨54,457⟩]⟩, ⟨0, [⟨51,457⟩]⟩,
    ⟨0, [⟨48,457⟩]⟩, ⟨0, [⟨44,457⟩]⟩,
    ⟨0, [⟨41,457⟩]⟩, ⟨0, [⟨38,457⟩]⟩,
    ⟨0, [⟨35,456⟩]⟩, ⟨0, [⟨32,456⟩]⟩,
    ⟨0, [⟨29,455⟩]⟩, ⟨0, [⟨27,455⟩]⟩,
    ⟨0, [⟨24,454⟩]⟩, ⟨0, [⟨22,453⟩]⟩,
    ⟨0, [⟨19,453⟩]⟩, ⟨0, [⟨17,452⟩]⟩,
    ⟨0, [⟨15,451⟩]⟩, ⟨0, [⟨14,450⟩]⟩,
    ⟨0, [⟨12,449⟩]⟩, ⟨0, [⟨11,447⟩]⟩,
    ⟨0, [⟨10,446⟩]⟩, ⟨0, [⟨9,445⟩]⟩,
    ⟨0, [⟨9,443⟩]⟩, ⟨0, [⟨9,442⟩]⟩,
    ⟨0, [⟨9,440⟩]⟩, ⟨37, [⟨9,438⟩]⟩,
    ⟨53, [⟨9,437⟩]⟩, ⟨66, [⟨8,435⟩]⟩,
    ⟨76, [⟨7,433⟩]⟩, ⟨86, [⟨6,430⟩]⟩,
    ⟨95, [⟨3,428⟩]⟩, ⟨103, [⟨0,426⟩]⟩,
    ⟨110, [⟨0,424⟩]⟩,
    ⟨118, [⟨0,421⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_096 : Segment quarter 127 96 128 17575 :=
  Segment.checked 96 128 17575 [
    ⟨124, [⟨0,419⟩]⟩, ⟨131, [⟨0,416⟩]⟩,
    ⟨137, [⟨0,413⟩]⟩, ⟨143, [⟨0,411⟩]⟩,
    ⟨148, [⟨0,408⟩]⟩, ⟨154, [⟨0,405⟩]⟩,
    ⟨159, [⟨0,402⟩]⟩, ⟨163, [⟨0,399⟩]⟩,
    ⟨168, [⟨0,396⟩]⟩, ⟨172, [⟨0,392⟩]⟩,
    ⟨176, [⟨0,389⟩]⟩, ⟨180, [⟨0,385⟩]⟩,
    ⟨184, [⟨0,382⟩]⟩, ⟨187, [⟨0,378⟩]⟩,
    ⟨190, [⟨0,374⟩]⟩, ⟨193, [⟨0,370⟩]⟩,
    ⟨196, [⟨0,367⟩]⟩, ⟨198, [⟨0,362⟩]⟩,
    ⟨201, [⟨0,358⟩]⟩, ⟨203, [⟨0,354⟩]⟩,
    ⟨205, [⟨0,350⟩]⟩, ⟨206, [⟨0,345⟩]⟩,
    ⟨208, [⟨0,341⟩]⟩, ⟨209, [⟨0,336⟩]⟩,
    ⟨210, [⟨0,331⟩]⟩, ⟨210, [⟨0,327⟩]⟩,
    ⟨211, [⟨0,322⟩]⟩, ⟨211, [⟨0,316⟩]⟩,
    ⟨211, [⟨0,311⟩]⟩, ⟨210, [⟨0,306⟩]⟩,
    ⟨209, [⟨0,300⟩]⟩,
    ⟨208, [⟨0,295⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_128 : Segment quarter 127 128 160 8721 :=
  Segment.checked 128 160 8721 [
    ⟨207, [⟨0,289⟩]⟩, ⟨205, [⟨0,283⟩]⟩,
    ⟨203, [⟨0,277⟩]⟩, ⟨201, [⟨0,271⟩]⟩,
    ⟨199, [⟨0,265⟩]⟩, ⟨196, [⟨0,258⟩]⟩,
    ⟨193, [⟨0,252⟩]⟩, ⟨189, [⟨0,245⟩]⟩,
    ⟨186, [⟨0,238⟩]⟩, ⟨182, [⟨0,230⟩]⟩,
    ⟨177, [⟨0,223⟩]⟩, ⟨172, [⟨0,215⟩]⟩,
    ⟨167, [⟨0,207⟩]⟩, ⟨162, [⟨0,198⟩]⟩,
    ⟨156, [⟨0,190⟩]⟩, ⟨149, [⟨0,180⟩]⟩,
    ⟨142, [⟨0,170⟩]⟩, ⟨134, [⟨0,160⟩]⟩,
    ⟨126, [⟨0,149⟩]⟩, ⟨116, [⟨0,137⟩]⟩,
    ⟨106, [⟨0,124⟩]⟩, ⟨94, [⟨0,109⟩]⟩,
    ⟨80, [⟨0,93⟩]⟩, ⟨63, [⟨0,72⟩]⟩,
    ⟨38, [⟨0,43⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_160 : Segment quarter 127 160 192 0 :=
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
theorem segment127_192 : Segment quarter 127 192 224 0 :=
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
theorem segment127_224 : Segment quarter 127 224 256 0 :=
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
theorem segment127_256 : Segment quarter 127 256 288 0 :=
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
theorem segment127_288 : Segment quarter 127 288 320 0 :=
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
theorem segment127_320 : Segment quarter 127 320 352 0 :=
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
theorem segment127_352 : Segment quarter 127 352 384 8534 :=
  Segment.checked 352 384 8534 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨21, [⟨0,22⟩]⟩,
    ⟨54, [⟨0,62⟩]⟩, ⟨74, [⟨0,85⟩]⟩,
    ⟨89, [⟨0,103⟩]⟩, ⟨101, [⟨0,119⟩]⟩,
    ⟨112, [⟨0,132⟩]⟩, ⟨122, [⟨0,144⟩]⟩,
    ⟨131, [⟨0,156⟩]⟩, ⟨139, [⟨0,167⟩]⟩,
    ⟨146, [⟨0,177⟩]⟩, ⟨153, [⟨0,186⟩]⟩,
    ⟨159, [⟨0,195⟩]⟩, ⟨165, [⟨0,204⟩]⟩,
    ⟨171, [⟨0,212⟩]⟩, ⟨176, [⟨0,220⟩]⟩,
    ⟨180, [⟨0,228⟩]⟩, ⟨184, [⟨0,235⟩]⟩,
    ⟨188, [⟨0,242⟩]⟩, ⟨192, [⟨0,249⟩]⟩,
    ⟨195, [⟨0,256⟩]⟩, ⟨198, [⟨0,262⟩]⟩,
    ⟨201, [⟨0,269⟩]⟩, ⟨203, [⟨0,275⟩]⟩,
    ⟨205, [⟨0,281⟩]⟩,
    ⟨207, [⟨0,287⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_384 : Segment quarter 127 384 416 17603 :=
  Segment.checked 384 416 17603 [
    ⟨208, [⟨0,293⟩]⟩, ⟨210, [⟨0,299⟩]⟩,
    ⟨210, [⟨0,304⟩]⟩, ⟨211, [⟨0,309⟩]⟩,
    ⟨212, [⟨0,315⟩]⟩, ⟨212, [⟨0,320⟩]⟩,
    ⟨211, [⟨0,325⟩]⟩, ⟨211, [⟨0,330⟩]⟩,
    ⟨210, [⟨0,335⟩]⟩, ⟨209, [⟨0,339⟩]⟩,
    ⟨208, [⟨0,344⟩]⟩, ⟨206, [⟨0,348⟩]⟩,
    ⟨204, [⟨0,353⟩]⟩, ⟨202, [⟨0,357⟩]⟩,
    ⟨200, [⟨0,361⟩]⟩, ⟨198, [⟨0,365⟩]⟩,
    ⟨195, [⟨0,369⟩]⟩, ⟨193, [⟨0,373⟩]⟩,
    ⟨189, [⟨0,377⟩]⟩, ⟨186, [⟨0,381⟩]⟩,
    ⟨183, [⟨0,384⟩]⟩, ⟨179, [⟨0,388⟩]⟩,
    ⟨175, [⟨0,391⟩]⟩, ⟨171, [⟨0,395⟩]⟩,
    ⟨166, [⟨0,398⟩]⟩, ⟨162, [⟨0,401⟩]⟩,
    ⟨157, [⟨0,404⟩]⟩, ⟨152, [⟨0,407⟩]⟩,
    ⟨146, [⟨0,410⟩]⟩, ⟨141, [⟨0,413⟩]⟩,
    ⟨135, [⟨0,416⟩]⟩,
    ⟨129, [⟨0,418⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_416 : Segment quarter 127 416 448 14513 :=
  Segment.checked 416 448 14513 [
    ⟨122, [⟨0,421⟩]⟩, ⟨115, [⟨0,423⟩]⟩,
    ⟨108, [⟨0,426⟩]⟩, ⟨100, [⟨0,428⟩]⟩,
    ⟨92, [⟨4,430⟩]⟩, ⟨83, [⟨7,432⟩]⟩,
    ⟨73, [⟨8,434⟩]⟩, ⟨61, [⟨8,436⟩]⟩,
    ⟨48, [⟨9,438⟩]⟩, ⟨30, [⟨9,440⟩]⟩,
    ⟨0, [⟨9,442⟩]⟩, ⟨0, [⟨9,443⟩]⟩,
    ⟨0, [⟨9,445⟩]⟩, ⟨0, [⟨10,446⟩]⟩,
    ⟨0, [⟨10,448⟩]⟩, ⟨0, [⟨11,449⟩]⟩,
    ⟨0, [⟨13,450⟩]⟩, ⟨0, [⟨14,451⟩]⟩,
    ⟨0, [⟨16,452⟩]⟩, ⟨0, [⟨18,453⟩]⟩,
    ⟨0, [⟨20,454⟩]⟩, ⟨0, [⟨22,455⟩]⟩,
    ⟨0, [⟨25,455⟩]⟩, ⟨0, [⟨28,456⟩]⟩,
    ⟨0, [⟨30,456⟩]⟩, ⟨0, [⟨33,457⟩]⟩,
    ⟨0, [⟨36,457⟩]⟩, ⟨0, [⟨39,457⟩]⟩,
    ⟨0, [⟨42,458⟩]⟩, ⟨0, [⟨45,458⟩]⟩,
    ⟨0, [⟨49,458⟩]⟩,
    ⟨0, [⟨52,458⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_448 : Segment quarter 127 448 480 14649 :=
  Segment.checked 448 480 14649 [
    ⟨0, [⟨56,457⟩]⟩, ⟨0, [⟨59,457⟩]⟩,
    ⟨0, [⟨63,457⟩]⟩, ⟨0, [⟨66,456⟩]⟩,
    ⟨0, [⟨70,456⟩]⟩, ⟨0, [⟨74,455⟩]⟩,
    ⟨0, [⟨78,455⟩]⟩, ⟨0, [⟨82,454⟩]⟩,
    ⟨0, [⟨86,453⟩]⟩, ⟨0, [⟨90,452⟩]⟩,
    ⟨0, [⟨94,451⟩]⟩, ⟨0, [⟨98,450⟩]⟩,
    ⟨0, [⟨103,449⟩]⟩, ⟨0, [⟨107,448⟩]⟩,
    ⟨35, [⟨0,34⟩, ⟨112,446⟩]⟩, ⟨53, [⟨0,56⟩, ⟨117,445⟩]⟩,
    ⟨68, [⟨0,71⟩, ⟨121,444⟩]⟩, ⟨80, [⟨0,83⟩, ⟨126,442⟩]⟩,
    ⟨91, [⟨0,93⟩, ⟨131,441⟩]⟩, ⟨101, [⟨0,102⟩, ⟨137,439⟩]⟩,
    ⟨110, [⟨0,111⟩, ⟨142,437⟩]⟩, ⟨119, [⟨0,118⟩, ⟨147,436⟩]⟩,
    ⟨128, [⟨0,124⟩, ⟨153,434⟩]⟩, ⟨136, [⟨0,130⟩, ⟨158,432⟩]⟩,
    ⟨144, [⟨0,136⟩, ⟨163,430⟩]⟩, ⟨151, [⟨0,142⟩, ⟨168,428⟩]⟩,
    ⟨159, [⟨0,147⟩, ⟨173,426⟩]⟩, ⟨166, [⟨0,152⟩, ⟨178,423⟩]⟩,
    ⟨172, [⟨0,158⟩, ⟨182,421⟩]⟩, ⟨179, [⟨0,163⟩, ⟨186,419⟩]⟩,
    ⟨185, [⟨0,168⟩, ⟨190,416⟩]⟩,
    ⟨192, [⟨0,173⟩, ⟨194,414⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment127_480 : Segment quarter 127 480 512 19651 :=
  Segment.checked 480 512 19651 [
    ⟨198, [⟨0,179⟩, ⟨197,411⟩]⟩, ⟨203, [⟨0,184⟩, ⟨199,409⟩]⟩,
    ⟨209, [⟨0,191⟩, ⟨199,204⟩, ⟨204,406⟩]⟩, ⟨215, [⟨0,198⟩, ⟨198,204⟩, ⟨204,240⟩, ⟨240,403⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,204⟩, ⟨204,216⟩, ⟨216,401⟩]⟩, ⟨225, [⟨0,204⟩, ⟨204,216⟩, ⟨216,398⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,216⟩, ⟨216,395⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,216⟩, ⟨216,240⟩, ⟨240,392⟩]⟩,
    ⟨239, [⟨0,216⟩, ⟨216,240⟩, ⟨240,389⟩]⟩, ⟨244, [⟨0,216⟩, ⟨216,240⟩, ⟨240,386⟩]⟩,
    ⟨248, [⟨0,216⟩, ⟨216,240⟩, ⟨240,383⟩]⟩, ⟨252, [⟨0,216⟩, ⟨216,240⟩, ⟨240,379⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,240⟩, ⟨240,376⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,240⟩, ⟨240,360⟩, ⟨360,373⟩]⟩,
    ⟨263, [⟨0,240⟩, ⟨240,288⟩, ⟨288,369⟩]⟩, ⟨266, [⟨0,240⟩, ⟨240,264⟩, ⟨264,366⟩]⟩,
    ⟨270, [⟨0,240⟩, ⟨240,264⟩, ⟨264,362⟩]⟩, ⟨273, [⟨0,240⟩, ⟨240,264⟩, ⟨264,358⟩]⟩,
    ⟨275, [⟨0,240⟩, ⟨240,264⟩, ⟨264,355⟩]⟩, ⟨278, [⟨0,240⟩, ⟨240,264⟩, ⟨264,351⟩]⟩,
    ⟨280, [⟨0,240⟩, ⟨240,264⟩, ⟨264,347⟩]⟩, ⟨283, [⟨0,264⟩, ⟨264,288⟩, ⟨288,343⟩]⟩,
    ⟨285, [⟨0,264⟩, ⟨264,288⟩, ⟨288,338⟩]⟩, ⟨287, [⟨0,264⟩, ⟨264,288⟩, ⟨288,334⟩]⟩,
    ⟨288, [⟨0,264⟩, ⟨264,288⟩, ⟨288,329⟩]⟩, ⟨290, [⟨0,264⟩, ⟨264,288⟩, ⟨288,324⟩]⟩,
    ⟨291, [⟨0,278⟩, ⟨288,318⟩]⟩, ⟨292, [⟨0,275⟩, ⟨302,307⟩]⟩,
    ⟨293, [⟨0,274⟩]⟩, ⟨294, [⟨0,274⟩]⟩,
    ⟨294, [⟨0,274⟩]⟩,
    ⟨295, [⟨0,274⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row127 : Segment quarter 127 0 512 149867 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment127_000 segment127_032) (Segment.join segment127_064 segment127_096)) (Segment.join (Segment.join segment127_128 segment127_160) (Segment.join segment127_192 segment127_224))) (Segment.join (Segment.join (Segment.join segment127_256 segment127_288) (Segment.join segment127_320 segment127_352)) (Segment.join (Segment.join segment127_384 segment127_416) (Segment.join segment127_448 segment127_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(120:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+120
  have hk0 : 120 ≤ k := by dsimp [k]; omega
  have hk1 : k < 128 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row120,by decide⟩
    · exact ⟨_,row121,by decide⟩
    · exact ⟨_,row122,by decide⟩
    · exact ⟨_,row123,by decide⟩
    · exact ⟨_,row124,by decide⟩
    · exact ⟨_,row125,by decide⟩
    · exact ⟨_,row126,by decide⟩
    · exact ⟨_,row127,by decide⟩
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

