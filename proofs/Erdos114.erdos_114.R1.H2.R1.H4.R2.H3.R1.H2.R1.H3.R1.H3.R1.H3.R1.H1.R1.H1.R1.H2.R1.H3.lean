import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean (LTS 9157994). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H3.lean (via LTS Wiki)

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
theorem segment048_000 : Segment quarter 48 0 32 21560 :=
  Segment.checked 0 32 21560 [
    ⟨164, [⟨0,144⟩, ⟨144,479⟩]⟩, ⟨170, [⟨0,144⟩, ⟨144,477⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,475⟩]⟩, ⟨181, [⟨0,96⟩, ⟨96,192⟩, ⟨192,473⟩]⟩,
    ⟨187, [⟨0,96⟩, ⟨96,192⟩, ⟨192,471⟩]⟩, ⟨192, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,404⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,400⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,396⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,389⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_032 : Segment quarter 48 32 64 18588 :=
  Segment.checked 32 64 18588 [
    ⟨284, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,377⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,373⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,369⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,365⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨281, [⟨0,312⟩, ⟨312,334⟩]⟩, ⟨279, [⟨0,312⟩, ⟨312,330⟩]⟩,
    ⟨278, [⟨0,312⟩, ⟨312,325⟩]⟩, ⟨276, [⟨0,312⟩, ⟨312,320⟩]⟩,
    ⟨273, [⟨0,312⟩, ⟨312,316⟩]⟩, ⟨271, [⟨0,311⟩]⟩,
    ⟨268, [⟨0,306⟩]⟩, ⟨266, [⟨0,301⟩]⟩,
    ⟨263, [⟨0,296⟩]⟩, ⟨259, [⟨0,291⟩]⟩,
    ⟨256, [⟨0,285⟩]⟩, ⟨252, [⟨0,280⟩]⟩,
    ⟨248, [⟨0,275⟩]⟩, ⟨244, [⟨0,269⟩]⟩,
    ⟨240, [⟨0,264⟩]⟩, ⟨236, [⟨0,258⟩]⟩,
    ⟨231, [⟨0,252⟩]⟩, ⟨226, [⟨0,246⟩]⟩,
    ⟨221, [⟨0,240⟩]⟩,
    ⟨215, [⟨0,234⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_064 : Segment quarter 48 64 96 7411 :=
  Segment.checked 64 96 7411 [
    ⟨210, [⟨0,228⟩]⟩, ⟨204, [⟨0,221⟩]⟩,
    ⟨198, [⟨0,215⟩]⟩, ⟨191, [⟨0,208⟩]⟩,
    ⟨185, [⟨0,201⟩]⟩, ⟨178, [⟨0,193⟩]⟩,
    ⟨170, [⟨0,186⟩]⟩, ⟨163, [⟨0,178⟩]⟩,
    ⟨155, [⟨0,169⟩]⟩, ⟨146, [⟨0,161⟩]⟩,
    ⟨137, [⟨0,151⟩]⟩, ⟨128, [⟨0,141⟩]⟩,
    ⟨117, [⟨0,130⟩]⟩, ⟨106, [⟨0,118⟩]⟩,
    ⟨94, [⟨0,105⟩]⟩, ⟨80, [⟨0,90⟩]⟩,
    ⟨64, [⟨0,72⟩]⟩, ⟨42, [⟨0,46⟩, ⟨239,282⟩]⟩,
    ⟨0, [⟨227,292⟩]⟩, ⟨0, [⟨217,300⟩]⟩,
    ⟨0, [⟨209,306⟩]⟩, ⟨0, [⟨202,311⟩]⟩,
    ⟨0, [⟨195,316⟩]⟩, ⟨0, [⟨188,320⟩]⟩,
    ⟨0, [⟨182,324⟩]⟩, ⟨0, [⟨176,328⟩]⟩,
    ⟨0, [⟨171,331⟩]⟩, ⟨0, [⟨165,334⟩]⟩,
    ⟨0, [⟨160,337⟩]⟩, ⟨0, [⟨154,340⟩]⟩,
    ⟨0, [⟨149,342⟩]⟩,
    ⟨0, [⟨144,345⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_096 : Segment quarter 48 96 128 9150 :=
  Segment.checked 96 128 9150 [
    ⟨0, [⟨139,347⟩]⟩, ⟨0, [⟨134,349⟩]⟩,
    ⟨0, [⟨129,351⟩]⟩, ⟨0, [⟨124,352⟩]⟩,
    ⟨0, [⟨120,354⟩]⟩, ⟨0, [⟨115,356⟩]⟩,
    ⟨0, [⟨111,357⟩]⟩, ⟨0, [⟨106,358⟩]⟩,
    ⟨0, [⟨102,360⟩]⟩, ⟨0, [⟨98,361⟩]⟩,
    ⟨0, [⟨93,362⟩]⟩, ⟨0, [⟨89,362⟩]⟩,
    ⟨0, [⟨85,363⟩]⟩, ⟨0, [⟨81,364⟩]⟩,
    ⟨0, [⟨77,364⟩]⟩, ⟨0, [⟨73,365⟩]⟩,
    ⟨0, [⟨69,365⟩]⟩, ⟨0, [⟨65,365⟩]⟩,
    ⟨0, [⟨62,365⟩]⟩, ⟨0, [⟨58,365⟩]⟩,
    ⟨0, [⟨55,365⟩]⟩, ⟨0, [⟨51,365⟩]⟩,
    ⟨0, [⟨48,364⟩]⟩, ⟨0, [⟨44,364⟩]⟩,
    ⟨0, [⟨41,363⟩]⟩, ⟨0, [⟨38,363⟩]⟩,
    ⟨0, [⟨35,362⟩]⟩, ⟨0, [⟨32,361⟩]⟩,
    ⟨0, [⟨29,360⟩]⟩, ⟨0, [⟨27,359⟩]⟩,
    ⟨0, [⟨24,358⟩]⟩,
    ⟨0, [⟨22,357⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_128 : Segment quarter 48 128 160 12287 :=
  Segment.checked 128 160 12287 [
    ⟨0, [⟨19,355⟩]⟩, ⟨0, [⟨17,354⟩]⟩,
    ⟨0, [⟨15,352⟩]⟩, ⟨0, [⟨13,351⟩]⟩,
    ⟨0, [⟨12,349⟩]⟩, ⟨0, [⟨10,347⟩]⟩,
    ⟨0, [⟨9,345⟩]⟩, ⟨0, [⟨9,343⟩]⟩,
    ⟨0, [⟨8,341⟩]⟩, ⟨0, [⟨8,339⟩]⟩,
    ⟨0, [⟨8,336⟩]⟩, ⟨22, [⟨8,334⟩]⟩,
    ⟨45, [⟨8,331⟩]⟩, ⟨60, [⟨8,328⟩]⟩,
    ⟨71, [⟨7,326⟩]⟩, ⟨81, [⟨6,323⟩]⟩,
    ⟨90, [⟨5,320⟩]⟩, ⟨97, [⟨0,316⟩]⟩,
    ⟨104, [⟨0,313⟩]⟩, ⟨111, [⟨0,310⟩]⟩,
    ⟨116, [⟨0,306⟩]⟩, ⟨121, [⟨0,303⟩]⟩,
    ⟨126, [⟨0,299⟩]⟩, ⟨130, [⟨0,295⟩]⟩,
    ⟨134, [⟨0,292⟩]⟩, ⟨138, [⟨0,287⟩]⟩,
    ⟨141, [⟨0,283⟩]⟩, ⟨144, [⟨0,279⟩]⟩,
    ⟨146, [⟨0,275⟩]⟩, ⟨149, [⟨0,270⟩]⟩,
    ⟨150, [⟨0,266⟩]⟩,
    ⟨152, [⟨0,261⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_160 : Segment quarter 48 160 192 7331 :=
  Segment.checked 160 192 7331 [
    ⟨153, [⟨0,256⟩]⟩, ⟨154, [⟨0,251⟩]⟩,
    ⟨155, [⟨0,245⟩]⟩, ⟨155, [⟨0,240⟩]⟩,
    ⟨154, [⟨0,235⟩]⟩, ⟨154, [⟨0,229⟩]⟩,
    ⟨153, [⟨0,223⟩]⟩, ⟨151, [⟨0,217⟩]⟩,
    ⟨149, [⟨0,210⟩]⟩, ⟨147, [⟨0,204⟩]⟩,
    ⟨144, [⟨0,197⟩]⟩, ⟨141, [⟨0,190⟩]⟩,
    ⟨138, [⟨0,183⟩]⟩, ⟨134, [⟨0,175⟩]⟩,
    ⟨129, [⟨0,167⟩]⟩, ⟨125, [⟨0,158⟩]⟩,
    ⟨119, [⟨0,149⟩]⟩, ⟨113, [⟨0,140⟩]⟩,
    ⟨106, [⟨0,129⟩]⟩, ⟨98, [⟨0,118⟩]⟩,
    ⟨89, [⟨0,106⟩]⟩, ⟨78, [⟨0,92⟩]⟩,
    ⟨65, [⟨0,76⟩]⟩, ⟨48, [⟨0,54⟩]⟩,
    ⟨19, [⟨0,16⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_192 : Segment quarter 48 192 224 0 :=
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
theorem segment048_224 : Segment quarter 48 224 256 0 :=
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
theorem segment048_256 : Segment quarter 48 256 288 0 :=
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
theorem segment048_288 : Segment quarter 48 288 320 4894 :=
  Segment.checked 288 320 4894 [
    ⟨0, []⟩, ⟨30, [⟨0,14⟩]⟩,
    ⟨42, [⟨0,43⟩]⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨57, [⟨0,70⟩]⟩, ⟨62, [⟨0,80⟩]⟩,
    ⟨66, [⟨0,88⟩]⟩, ⟨69, [⟨0,96⟩]⟩,
    ⟨71, [⟨0,103⟩]⟩, ⟨72, [⟨0,109⟩]⟩,
    ⟨72, [⟨0,115⟩]⟩, ⟨71, [⟨0,121⟩]⟩,
    ⟨69, [⟨7,126⟩]⟩, ⟨67, [⟨10,131⟩]⟩,
    ⟨64, [⟨11,136⟩]⟩, ⟨59, [⟨12,141⟩]⟩,
    ⟨54, [⟨13,145⟩]⟩, ⟨47, [⟨13,149⟩]⟩,
    ⟨38, [⟨13,153⟩]⟩, ⟨24, [⟨13,156⟩]⟩,
    ⟨0, [⟨13,159⟩]⟩, ⟨0, [⟨12,163⟩]⟩,
    ⟨0, [⟨12,165⟩]⟩, ⟨0, [⟨13,168⟩]⟩,
    ⟨0, [⟨13,171⟩]⟩, ⟨0, [⟨14,173⟩]⟩,
    ⟨0, [⟨16,175⟩]⟩, ⟨0, [⟨18,177⟩]⟩,
    ⟨0, [⟨20,179⟩]⟩, ⟨0, [⟨22,180⟩]⟩,
    ⟨0, [⟨25,181⟩]⟩,
    ⟨0, [⟨29,183⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_320 : Segment quarter 48 320 352 1584 :=
  Segment.checked 320 352 1584 [
    ⟨0, [⟨32,184⟩]⟩, ⟨0, [⟨36,184⟩]⟩,
    ⟨0, [⟨40,185⟩]⟩, ⟨0, [⟨44,185⟩]⟩,
    ⟨0, [⟨49,185⟩]⟩, ⟨0, [⟨53,184⟩]⟩,
    ⟨0, [⟨59,183⟩]⟩, ⟨0, [⟨64,182⟩]⟩,
    ⟨0, [⟨70,180⟩]⟩, ⟨0, [⟨77,178⟩]⟩,
    ⟨0, [⟨84,175⟩]⟩, ⟨0, [⟨92,171⟩]⟩,
    ⟨0, [⟨102,166⟩]⟩, ⟨0, [⟨114,158⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_352 : Segment quarter 48 352 384 0 :=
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
theorem segment048_384 : Segment quarter 48 384 416 9155 :=
  Segment.checked 384 416 9155 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨65, [⟨0,74⟩]⟩, ⟨83, [⟨0,95⟩]⟩,
    ⟨97, [⟨0,112⟩]⟩, ⟨110, [⟨0,127⟩]⟩,
    ⟨122, [⟨0,140⟩]⟩, ⟨132, [⟨0,152⟩]⟩,
    ⟨141, [⟨0,163⟩]⟩, ⟨150, [⟨0,174⟩]⟩,
    ⟨158, [⟨0,184⟩]⟩, ⟨166, [⟨0,193⟩]⟩,
    ⟨173, [⟨0,202⟩]⟩, ⟨180, [⟨0,211⟩]⟩,
    ⟨186, [⟨0,219⟩]⟩, ⟨192, [⟨0,227⟩]⟩,
    ⟨198, [⟨0,235⟩]⟩, ⟨203, [⟨0,242⟩]⟩,
    ⟨208, [⟨0,250⟩]⟩, ⟨213, [⟨0,257⟩]⟩,
    ⟨217, [⟨0,264⟩]⟩, ⟨221, [⟨0,270⟩]⟩,
    ⟨225, [⟨0,277⟩]⟩, ⟨229, [⟨0,283⟩]⟩,
    ⟨232, [⟨0,289⟩]⟩,
    ⟨235, [⟨0,296⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_416 : Segment quarter 48 416 448 19845 :=
  Segment.checked 416 448 19845 [
    ⟨238, [⟨0,301⟩]⟩, ⟨241, [⟨0,307⟩]⟩,
    ⟨243, [⟨0,313⟩]⟩, ⟨246, [⟨0,319⟩]⟩,
    ⟨247, [⟨0,324⟩]⟩, ⟨249, [⟨0,330⟩]⟩,
    ⟨251, [⟨0,335⟩]⟩, ⟨252, [⟨0,340⟩]⟩,
    ⟨253, [⟨0,345⟩]⟩, ⟨254, [⟨0,350⟩]⟩,
    ⟨254, [⟨0,355⟩]⟩, ⟨254, [⟨0,360⟩]⟩,
    ⟨254, [⟨0,365⟩]⟩, ⟨254, [⟨0,369⟩]⟩,
    ⟨254, [⟨0,374⟩]⟩, ⟨253, [⟨0,378⟩]⟩,
    ⟨252, [⟨0,383⟩]⟩, ⟨251, [⟨0,387⟩]⟩,
    ⟨249, [⟨0,391⟩]⟩, ⟨248, [⟨0,395⟩]⟩,
    ⟨246, [⟨0,399⟩]⟩, ⟨244, [⟨0,403⟩]⟩,
    ⟨242, [⟨0,407⟩]⟩, ⟨240, [⟨0,411⟩]⟩,
    ⟨237, [⟨0,415⟩]⟩, ⟨235, [⟨0,419⟩]⟩,
    ⟨232, [⟨0,422⟩]⟩, ⟨229, [⟨0,426⟩]⟩,
    ⟨226, [⟨0,429⟩]⟩, ⟨223, [⟨0,433⟩]⟩,
    ⟨219, [⟨0,436⟩]⟩,
    ⟨215, [⟨0,439⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_448 : Segment quarter 48 448 480 19157 :=
  Segment.checked 448 480 19157 [
    ⟨211, [⟨0,442⟩]⟩, ⟨207, [⟨0,445⟩]⟩,
    ⟨203, [⟨0,448⟩]⟩, ⟨199, [⟨0,451⟩]⟩,
    ⟨195, [⟨0,454⟩]⟩, ⟨190, [⟨0,457⟩]⟩,
    ⟨185, [⟨0,459⟩]⟩, ⟨180, [⟨0,462⟩]⟩,
    ⟨175, [⟨0,464⟩]⟩, ⟨170, [⟨0,467⟩]⟩,
    ⟨165, [⟨0,469⟩]⟩, ⟨159, [⟨0,472⟩]⟩,
    ⟨154, [⟨0,474⟩]⟩, ⟨148, [⟨0,476⟩]⟩,
    ⟨142, [⟨0,478⟩]⟩, ⟨136, [⟨0,480⟩]⟩,
    ⟨130, [⟨0,482⟩]⟩, ⟨123, [⟨0,484⟩]⟩,
    ⟨117, [⟨0,485⟩]⟩, ⟨110, [⟨0,487⟩]⟩,
    ⟨104, [⟨0,489⟩]⟩, ⟨97, [⟨0,490⟩]⟩,
    ⟨90, [⟨0,492⟩]⟩, ⟨82, [⟨0,493⟩]⟩,
    ⟨75, [⟨10,494⟩]⟩, ⟨67, [⟨14,495⟩]⟩,
    ⟨59, [⟨16,497⟩]⟩, ⟨50, [⟨17,498⟩]⟩,
    ⟨40, [⟨18,499⟩]⟩, ⟨29, [⟨18,499⟩]⟩,
    ⟨13, [⟨19,500⟩]⟩,
    ⟨0, [⟨19,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment048_480 : Segment quarter 48 480 512 16820 :=
  Segment.checked 480 512 16820 [
    ⟨0, [⟨20,502⟩]⟩, ⟨0, [⟨21,502⟩]⟩,
    ⟨0, [⟨22,503⟩]⟩, ⟨0, [⟨24,503⟩]⟩,
    ⟨0, [⟨25,503⟩]⟩, ⟨0, [⟨28,503⟩]⟩,
    ⟨0, [⟨31,504⟩]⟩, ⟨0, [⟨34,504⟩]⟩,
    ⟨0, [⟨37,504⟩]⟩, ⟨0, [⟨41,503⟩]⟩,
    ⟨0, [⟨46,503⟩]⟩, ⟨0, [⟨50,503⟩]⟩,
    ⟨0, [⟨55,502⟩]⟩, ⟨9, [⟨60,502⟩]⟩,
    ⟨27, [⟨65,501⟩]⟩, ⟨39, [⟨0,3⟩, ⟨70,501⟩]⟩,
    ⟨49, [⟨0,24⟩, ⟨74,500⟩]⟩, ⟨58, [⟨0,35⟩, ⟨79,499⟩]⟩,
    ⟨66, [⟨0,43⟩, ⟨83,499⟩]⟩, ⟨74, [⟨0,51⟩, ⟨86,498⟩]⟩,
    ⟨82, [⟨0,58⟩, ⟨89,497⟩]⟩, ⟨90, [⟨0,65⟩, ⟨90,496⟩]⟩,
    ⟨97, [⟨0,73⟩, ⟨90,494⟩]⟩, ⟨104, [⟨0,84⟩, ⟨84,90⟩, ⟨90,96⟩, ⟨96,493⟩]⟩,
    ⟨112, [⟨0,72⟩, ⟨72,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩, ⟨118, [⟨0,96⟩, ⟨96,144⟩, ⟨144,491⟩]⟩,
    ⟨125, [⟨0,96⟩, ⟨96,144⟩, ⟨144,489⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,144⟩, ⟨144,488⟩]⟩,
    ⟨139, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,484⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,483⟩]⟩,
    ⟨158, [⟨0,96⟩, ⟨96,144⟩, ⟨144,481⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row048 : Segment quarter 48 0 512 147782 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment048_000 segment048_032) (Segment.join segment048_064 segment048_096)) (Segment.join (Segment.join segment048_128 segment048_160) (Segment.join segment048_192 segment048_224))) (Segment.join (Segment.join (Segment.join segment048_256 segment048_288) (Segment.join segment048_320 segment048_352)) (Segment.join (Segment.join segment048_384 segment048_416) (Segment.join segment048_448 segment048_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_000 : Segment quarter 49 0 32 21568 :=
  Segment.checked 0 32 21568 [
    ⟨167, [⟨0,144⟩, ⟨144,478⟩]⟩, ⟨173, [⟨0,144⟩, ⟨144,476⟩]⟩,
    ⟨178, [⟨0,144⟩, ⟨144,474⟩]⟩, ⟨184, [⟨0,96⟩, ⟨96,192⟩, ⟨192,472⟩]⟩,
    ⟨190, [⟨0,96⟩, ⟨96,192⟩, ⟨192,469⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,402⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,398⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,394⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,387⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_032 : Segment quarter 49 32 64 18476 :=
  Segment.checked 32 64 18476 [
    ⟨284, [⟨0,288⟩, ⟨288,383⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,379⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,375⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,341⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨281, [⟨0,312⟩, ⟨312,332⟩]⟩, ⟨279, [⟨0,312⟩, ⟨312,327⟩]⟩,
    ⟨277, [⟨0,312⟩, ⟨312,323⟩]⟩, ⟨275, [⟨0,312⟩, ⟨312,318⟩]⟩,
    ⟨272, [⟨0,313⟩]⟩, ⟨270, [⟨0,308⟩]⟩,
    ⟨267, [⟨0,303⟩]⟩, ⟨264, [⟨0,298⟩]⟩,
    ⟨261, [⟨0,293⟩]⟩, ⟨258, [⟨0,288⟩]⟩,
    ⟨254, [⟨0,283⟩]⟩, ⟨251, [⟨0,277⟩]⟩,
    ⟨247, [⟨0,272⟩]⟩, ⟨243, [⟨0,266⟩]⟩,
    ⟨238, [⟨0,261⟩]⟩, ⟨234, [⟨0,255⟩]⟩,
    ⟨229, [⟨0,249⟩]⟩, ⟨224, [⟨0,243⟩]⟩,
    ⟨218, [⟨0,237⟩]⟩,
    ⟨213, [⟨0,231⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_064 : Segment quarter 49 64 96 7441 :=
  Segment.checked 64 96 7441 [
    ⟨207, [⟨0,225⟩]⟩, ⟨201, [⟨0,218⟩]⟩,
    ⟨195, [⟨0,212⟩]⟩, ⟨188, [⟨0,205⟩]⟩,
    ⟨182, [⟨0,197⟩]⟩, ⟨175, [⟨0,190⟩]⟩,
    ⟨167, [⟨0,182⟩]⟩, ⟨159, [⟨0,174⟩]⟩,
    ⟨151, [⟨0,166⟩]⟩, ⟨142, [⟨0,157⟩]⟩,
    ⟨133, [⟨0,147⟩]⟩, ⟨123, [⟨0,137⟩]⟩,
    ⟨113, [⟨0,125⟩]⟩, ⟨101, [⟨0,113⟩]⟩,
    ⟨89, [⟨0,99⟩]⟩, ⟨74, [⟨0,83⟩]⟩,
    ⟨56, [⟨0,63⟩, ⟨240,283⟩]⟩, ⟨29, [⟨0,31⟩, ⟨228,293⟩]⟩,
    ⟨0, [⟨218,300⟩]⟩, ⟨0, [⟨210,307⟩]⟩,
    ⟨0, [⟨203,312⟩]⟩, ⟨0, [⟨196,317⟩]⟩,
    ⟨0, [⟨190,321⟩]⟩, ⟨0, [⟨183,325⟩]⟩,
    ⟨0, [⟨178,328⟩]⟩, ⟨0, [⟨172,332⟩]⟩,
    ⟨0, [⟨166,335⟩]⟩, ⟨0, [⟨161,338⟩]⟩,
    ⟨0, [⟨156,341⟩]⟩, ⟨0, [⟨150,343⟩]⟩,
    ⟨0, [⟨145,345⟩]⟩,
    ⟨0, [⟨140,348⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_096 : Segment quarter 49 96 128 9289 :=
  Segment.checked 96 128 9289 [
    ⟨0, [⟨135,350⟩]⟩, ⟨0, [⟨131,352⟩]⟩,
    ⟨0, [⟨126,353⟩]⟩, ⟨0, [⟨121,355⟩]⟩,
    ⟨0, [⟨116,357⟩]⟩, ⟨0, [⟨112,358⟩]⟩,
    ⟨0, [⟨108,359⟩]⟩, ⟨0, [⟨103,361⟩]⟩,
    ⟨0, [⟨99,362⟩]⟩, ⟨0, [⟨95,363⟩]⟩,
    ⟨0, [⟨90,364⟩]⟩, ⟨0, [⟨86,364⟩]⟩,
    ⟨0, [⟨82,365⟩]⟩, ⟨0, [⟨78,366⟩]⟩,
    ⟨0, [⟨74,366⟩]⟩, ⟨0, [⟨70,366⟩]⟩,
    ⟨0, [⟨67,367⟩]⟩, ⟨0, [⟨63,367⟩]⟩,
    ⟨0, [⟨59,367⟩]⟩, ⟨0, [⟨56,367⟩]⟩,
    ⟨0, [⟨52,366⟩]⟩, ⟨0, [⟨49,366⟩]⟩,
    ⟨0, [⟨45,366⟩]⟩, ⟨0, [⟨42,365⟩]⟩,
    ⟨0, [⟨39,364⟩]⟩, ⟨0, [⟨36,364⟩]⟩,
    ⟨0, [⟨33,363⟩]⟩, ⟨0, [⟨30,362⟩]⟩,
    ⟨0, [⟨28,361⟩]⟩, ⟨0, [⟨25,360⟩]⟩,
    ⟨0, [⟨22,358⟩]⟩,
    ⟨0, [⟨20,357⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_128 : Segment quarter 49 128 160 12381 :=
  Segment.checked 128 160 12381 [
    ⟨0, [⟨18,356⟩]⟩, ⟨0, [⟨16,354⟩]⟩,
    ⟨0, [⟨14,353⟩]⟩, ⟨0, [⟨12,351⟩]⟩,
    ⟨0, [⟨11,349⟩]⟩, ⟨0, [⟨10,347⟩]⟩,
    ⟨0, [⟨9,345⟩]⟩, ⟨0, [⟨8,343⟩]⟩,
    ⟨0, [⟨8,341⟩]⟩, ⟨0, [⟨8,339⟩]⟩,
    ⟨0, [⟨8,336⟩]⟩, ⟨39, [⟨8,334⟩]⟩,
    ⟨55, [⟨8,331⟩]⟩, ⟨68, [⟨7,328⟩]⟩,
    ⟨78, [⟨7,325⟩]⟩, ⟨87, [⟨5,322⟩]⟩,
    ⟨95, [⟨2,319⟩]⟩, ⟨102, [⟨0,316⟩]⟩,
    ⟨109, [⟨0,313⟩]⟩, ⟨115, [⟨0,309⟩]⟩,
    ⟨120, [⟨0,306⟩]⟩, ⟨125, [⟨0,302⟩]⟩,
    ⟨129, [⟨0,298⟩]⟩, ⟨133, [⟨0,295⟩]⟩,
    ⟨137, [⟨0,291⟩]⟩, ⟨140, [⟨0,287⟩]⟩,
    ⟨143, [⟨0,282⟩]⟩, ⟨146, [⟨0,278⟩]⟩,
    ⟨148, [⟨0,274⟩]⟩, ⟨150, [⟨0,269⟩]⟩,
    ⟨152, [⟨0,264⟩]⟩,
    ⟨153, [⟨0,259⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_160 : Segment quarter 49 160 192 7179 :=
  Segment.checked 160 192 7179 [
    ⟨154, [⟨0,254⟩]⟩, ⟨155, [⟨0,249⟩]⟩,
    ⟨156, [⟨0,244⟩]⟩, ⟨155, [⟨0,238⟩]⟩,
    ⟨155, [⟨0,233⟩]⟩, ⟨154, [⟨0,227⟩]⟩,
    ⟨153, [⟨0,221⟩]⟩, ⟨151, [⟨0,215⟩]⟩,
    ⟨149, [⟨0,208⟩]⟩, ⟨147, [⟨0,202⟩]⟩,
    ⟨144, [⟨0,195⟩]⟩, ⟨141, [⟨0,187⟩]⟩,
    ⟨137, [⟨0,180⟩]⟩, ⟨133, [⟨0,172⟩]⟩,
    ⟨128, [⟨0,164⟩]⟩, ⟨123, [⟨0,155⟩]⟩,
    ⟨117, [⟨0,146⟩]⟩, ⟨110, [⟨0,136⟩]⟩,
    ⟨103, [⟨0,125⟩]⟩, ⟨95, [⟨0,114⟩]⟩,
    ⟨85, [⟨0,101⟩]⟩, ⟨73, [⟨0,86⟩]⟩,
    ⟨59, [⟨0,68⟩]⟩, ⟨39, [⟨0,43⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_192 : Segment quarter 49 192 224 0 :=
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
theorem segment049_224 : Segment quarter 49 224 256 0 :=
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
theorem segment049_256 : Segment quarter 49 256 288 0 :=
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
theorem segment049_288 : Segment quarter 49 288 320 4881 :=
  Segment.checked 288 320 4881 [
    ⟨19, []⟩, ⟨35, [⟨0,29⟩]⟩,
    ⟨46, [⟨0,49⟩]⟩, ⟨53, [⟨0,63⟩]⟩,
    ⟨59, [⟨0,74⟩]⟩, ⟨63, [⟨0,83⟩]⟩,
    ⟨67, [⟨0,91⟩]⟩, ⟨69, [⟨0,98⟩]⟩,
    ⟨71, [⟨0,105⟩]⟩, ⟨71, [⟨0,111⟩]⟩,
    ⟨71, [⟨0,117⟩]⟩, ⟨69, [⟨5,122⟩]⟩,
    ⟨67, [⟨9,128⟩]⟩, ⟨64, [⟨11,132⟩]⟩,
    ⟨60, [⟨12,137⟩]⟩, ⟨55, [⟨13,141⟩]⟩,
    ⟨49, [⟨13,145⟩]⟩, ⟨41, [⟨13,149⟩]⟩,
    ⟨29, [⟨13,153⟩]⟩, ⟨0, [⟨13,156⟩]⟩,
    ⟨0, [⟨13,160⟩]⟩, ⟨0, [⟨13,162⟩]⟩,
    ⟨0, [⟨13,165⟩]⟩, ⟨0, [⟨13,168⟩]⟩,
    ⟨0, [⟨14,170⟩]⟩, ⟨0, [⟨15,172⟩]⟩,
    ⟨0, [⟨17,174⟩]⟩, ⟨0, [⟨19,176⟩]⟩,
    ⟨0, [⟨22,178⟩]⟩, ⟨0, [⟨25,179⟩]⟩,
    ⟨0, [⟨28,180⟩]⟩,
    ⟨0, [⟨31,181⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_320 : Segment quarter 49 320 352 1422 :=
  Segment.checked 320 352 1422 [
    ⟨0, [⟨35,182⟩]⟩, ⟨0, [⟨39,182⟩]⟩,
    ⟨0, [⟨43,183⟩]⟩, ⟨0, [⟨47,183⟩]⟩,
    ⟨0, [⟨52,182⟩]⟩, ⟨0, [⟨57,181⟩]⟩,
    ⟨0, [⟨63,180⟩]⟩, ⟨0, [⟨69,178⟩]⟩,
    ⟨0, [⟨76,176⟩]⟩, ⟨0, [⟨83,173⟩]⟩,
    ⟨0, [⟨91,169⟩]⟩, ⟨0, [⟨100,164⟩]⟩,
    ⟨0, [⟨112,156⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_352 : Segment quarter 49 352 384 0 :=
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
theorem segment049_384 : Segment quarter 49 384 416 9347 :=
  Segment.checked 384 416 9347 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨103, [⟨0,118⟩]⟩, ⟨115, [⟨0,132⟩]⟩,
    ⟨126, [⟨0,145⟩]⟩, ⟨136, [⟨0,157⟩]⟩,
    ⟨145, [⟨0,168⟩]⟩, ⟨153, [⟨0,178⟩]⟩,
    ⟨161, [⟨0,188⟩]⟩, ⟨169, [⟨0,197⟩]⟩,
    ⟨176, [⟨0,206⟩]⟩, ⟨182, [⟨0,214⟩]⟩,
    ⟨189, [⟨0,222⟩]⟩, ⟨194, [⟨0,230⟩]⟩,
    ⟨200, [⟨0,238⟩]⟩, ⟨205, [⟨0,245⟩]⟩,
    ⟨210, [⟨0,253⟩]⟩, ⟨215, [⟨0,260⟩]⟩,
    ⟨219, [⟨0,266⟩]⟩, ⟨223, [⟨0,273⟩]⟩,
    ⟨227, [⟨0,279⟩]⟩, ⟨230, [⟨0,286⟩]⟩,
    ⟨233, [⟨0,292⟩]⟩,
    ⟨236, [⟨0,298⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_416 : Segment quarter 49 416 448 19879 :=
  Segment.checked 416 448 19879 [
    ⟨239, [⟨0,304⟩]⟩, ⟨242, [⟨0,310⟩]⟩,
    ⟨244, [⟨0,315⟩]⟩, ⟨246, [⟨0,321⟩]⟩,
    ⟨248, [⟨0,326⟩]⟩, ⟨249, [⟨0,332⟩]⟩,
    ⟨251, [⟨0,337⟩]⟩, ⟨252, [⟨0,342⟩]⟩,
    ⟨253, [⟨0,347⟩]⟩, ⟨253, [⟨0,352⟩]⟩,
    ⟨254, [⟨0,357⟩]⟩, ⟨254, [⟨0,362⟩]⟩,
    ⟨254, [⟨0,367⟩]⟩, ⟨253, [⟨0,371⟩]⟩,
    ⟨253, [⟨0,376⟩]⟩, ⟨252, [⟨0,380⟩]⟩,
    ⟨251, [⟨0,384⟩]⟩, ⟨250, [⟨0,389⟩]⟩,
    ⟨248, [⟨0,393⟩]⟩, ⟨247, [⟨0,397⟩]⟩,
    ⟨245, [⟨0,401⟩]⟩, ⟨243, [⟨0,405⟩]⟩,
    ⟨241, [⟨0,409⟩]⟩, ⟨238, [⟨0,413⟩]⟩,
    ⟨236, [⟨0,416⟩]⟩, ⟨233, [⟨0,420⟩]⟩,
    ⟨230, [⟨0,424⟩]⟩, ⟨227, [⟨0,427⟩]⟩,
    ⟨224, [⟨0,431⟩]⟩, ⟨220, [⟨0,434⟩]⟩,
    ⟨217, [⟨0,437⟩]⟩,
    ⟨213, [⟨0,440⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_448 : Segment quarter 49 448 480 19031 :=
  Segment.checked 448 480 19031 [
    ⟨209, [⟨0,443⟩]⟩, ⟨205, [⟨0,446⟩]⟩,
    ⟨201, [⟨0,449⟩]⟩, ⟨196, [⟨0,452⟩]⟩,
    ⟨192, [⟨0,455⟩]⟩, ⟨187, [⟨0,458⟩]⟩,
    ⟨182, [⟨0,460⟩]⟩, ⟨177, [⟨0,463⟩]⟩,
    ⟨172, [⟨0,465⟩]⟩, ⟨167, [⟨0,468⟩]⟩,
    ⟨161, [⟨0,470⟩]⟩, ⟨156, [⟨0,472⟩]⟩,
    ⟨150, [⟨0,475⟩]⟩, ⟨144, [⟨0,477⟩]⟩,
    ⟨138, [⟨0,479⟩]⟩, ⟨132, [⟨0,481⟩]⟩,
    ⟨126, [⟨0,482⟩]⟩, ⟨120, [⟨0,484⟩]⟩,
    ⟨113, [⟨0,486⟩]⟩, ⟨106, [⟨0,488⟩]⟩,
    ⟨99, [⟨0,489⟩]⟩, ⟨92, [⟨0,491⟩]⟩,
    ⟨85, [⟨0,492⟩]⟩, ⟨78, [⟨8,493⟩]⟩,
    ⟨70, [⟨12,494⟩]⟩, ⟨62, [⟨15,496⟩]⟩,
    ⟨53, [⟨16,497⟩]⟩, ⟨44, [⟨17,498⟩]⟩,
    ⟨33, [⟨18,499⟩]⟩, ⟨20, [⟨18,500⟩]⟩,
    ⟨0, [⟨19,500⟩]⟩,
    ⟨0, [⟨19,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment049_480 : Segment quarter 49 480 512 16886 :=
  Segment.checked 480 512 16886 [
    ⟨0, [⟨20,502⟩]⟩, ⟨0, [⟨21,502⟩]⟩,
    ⟨0, [⟨23,502⟩]⟩, ⟨0, [⟨24,503⟩]⟩,
    ⟨0, [⟨26,503⟩]⟩, ⟨0, [⟨29,503⟩]⟩,
    ⟨0, [⟨32,503⟩]⟩, ⟨0, [⟨35,503⟩]⟩,
    ⟨0, [⟨39,503⟩]⟩, ⟨0, [⟨43,503⟩]⟩,
    ⟨0, [⟨48,503⟩]⟩, ⟨0, [⟨53,502⟩]⟩,
    ⟨0, [⟨57,502⟩]⟩, ⟨19, [⟨62,501⟩]⟩,
    ⟨33, [⟨67,501⟩]⟩, ⟨44, [⟨0,17⟩, ⟨72,500⟩]⟩,
    ⟨53, [⟨0,30⟩, ⟨77,499⟩]⟩, ⟨62, [⟨0,39⟩, ⟨81,499⟩]⟩,
    ⟨70, [⟨0,47⟩, ⟨85,498⟩]⟩, ⟨78, [⟨0,54⟩, ⟨88,497⟩]⟩,
    ⟨86, [⟨0,62⟩, ⟨90,496⟩]⟩, ⟨93, [⟨0,69⟩, ⟨90,495⟩]⟩,
    ⟨101, [⟨0,78⟩, ⟨90,96⟩, ⟨96,493⟩]⟩, ⟨108, [⟨0,84⟩, ⟨84,96⟩, ⟨96,492⟩]⟩,
    ⟨115, [⟨0,48⟩, ⟨48,96⟩, ⟨96,144⟩, ⟨144,491⟩]⟩, ⟨122, [⟨0,96⟩, ⟨96,144⟩, ⟨144,490⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,144⟩, ⟨144,488⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩,
    ⟨142, [⟨0,96⟩, ⟨96,144⟩, ⟨144,485⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,483⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,481⟩]⟩,
    ⟨161, [⟨0,144⟩, ⟨144,480⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row049 : Segment quarter 49 0 512 147780 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment049_000 segment049_032) (Segment.join segment049_064 segment049_096)) (Segment.join (Segment.join segment049_128 segment049_160) (Segment.join segment049_192 segment049_224))) (Segment.join (Segment.join (Segment.join segment049_256 segment049_288) (Segment.join segment049_320 segment049_352)) (Segment.join (Segment.join segment049_384 segment049_416) (Segment.join segment049_448 segment049_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_000 : Segment quarter 50 0 32 21571 :=
  Segment.checked 0 32 21571 [
    ⟨170, [⟨0,144⟩, ⟨144,476⟩]⟩, ⟨175, [⟨0,144⟩, ⟨144,474⟩]⟩,
    ⟨181, [⟨0,96⟩, ⟨96,192⟩, ⟨192,472⟩]⟩, ⟨187, [⟨0,96⟩, ⟨96,192⟩, ⟨192,470⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,400⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,396⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,392⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,388⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,385⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_032 : Segment quarter 50 32 64 18370 :=
  Segment.checked 32 64 18370 [
    ⟨285, [⟨0,288⟩, ⟨288,381⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,377⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,373⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,364⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,360⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,356⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨282, [⟨0,312⟩, ⟨312,334⟩]⟩,
    ⟨280, [⟨0,312⟩, ⟨312,329⟩]⟩, ⟨278, [⟨0,312⟩, ⟨312,325⟩]⟩,
    ⟨276, [⟨0,312⟩, ⟨312,320⟩]⟩, ⟨274, [⟨0,312⟩, ⟨312,315⟩]⟩,
    ⟨272, [⟨0,310⟩]⟩, ⟨269, [⟨0,306⟩]⟩,
    ⟨266, [⟨0,301⟩]⟩, ⟨263, [⟨0,296⟩]⟩,
    ⟨260, [⟨0,290⟩]⟩, ⟨256, [⟨0,285⟩]⟩,
    ⟨253, [⟨0,280⟩]⟩, ⟨249, [⟨0,275⟩]⟩,
    ⟨245, [⟨0,269⟩]⟩, ⟨241, [⟨0,264⟩]⟩,
    ⟨236, [⟨0,258⟩]⟩, ⟨232, [⟨0,252⟩]⟩,
    ⟨227, [⟨0,246⟩]⟩, ⟨222, [⟨0,241⟩]⟩,
    ⟨216, [⟨0,234⟩]⟩,
    ⟨211, [⟨0,228⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_064 : Segment quarter 50 64 96 7441 :=
  Segment.checked 64 96 7441 [
    ⟨205, [⟨0,222⟩]⟩, ⟨199, [⟨0,215⟩]⟩,
    ⟨192, [⟨0,208⟩]⟩, ⟨186, [⟨0,201⟩]⟩,
    ⟨179, [⟨0,194⟩]⟩, ⟨171, [⟨0,187⟩]⟩,
    ⟨164, [⟨0,179⟩]⟩, ⟨156, [⟨0,170⟩]⟩,
    ⟨148, [⟨0,162⟩]⟩, ⟨139, [⟨0,153⟩]⟩,
    ⟨129, [⟨0,143⟩]⟩, ⟨119, [⟨0,132⟩]⟩,
    ⟨108, [⟨0,120⟩]⟩, ⟨96, [⟨0,108⟩]⟩,
    ⟨83, [⟨0,93⟩]⟩, ⟨67, [⟨0,75⟩, ⟨241,284⟩]⟩,
    ⟨47, [⟨0,52⟩, ⟨229,294⟩]⟩, ⟨0, [⟨219,301⟩]⟩,
    ⟨0, [⟨211,307⟩]⟩, ⟨0, [⟨204,313⟩]⟩,
    ⟨0, [⟨197,317⟩]⟩, ⟨0, [⟨191,322⟩]⟩,
    ⟨0, [⟨185,326⟩]⟩, ⟨0, [⟨179,329⟩]⟩,
    ⟨0, [⟨173,333⟩]⟩, ⟨0, [⟨167,336⟩]⟩,
    ⟨0, [⟨162,339⟩]⟩, ⟨0, [⟨157,341⟩]⟩,
    ⟨0, [⟨152,344⟩]⟩, ⟨0, [⟨147,346⟩]⟩,
    ⟨0, [⟨142,349⟩]⟩,
    ⟨0, [⟨137,351⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_096 : Segment quarter 50 96 128 9423 :=
  Segment.checked 96 128 9423 [
    ⟨0, [⟨132,353⟩]⟩, ⟨0, [⟨127,354⟩]⟩,
    ⟨0, [⟨122,356⟩]⟩, ⟨0, [⟨118,358⟩]⟩,
    ⟨0, [⟨113,359⟩]⟩, ⟨0, [⟨109,361⟩]⟩,
    ⟨0, [⟨104,362⟩]⟩, ⟨0, [⟨100,363⟩]⟩,
    ⟨0, [⟨96,364⟩]⟩, ⟨0, [⟨92,365⟩]⟩,
    ⟨0, [⟨87,366⟩]⟩, ⟨0, [⟨83,366⟩]⟩,
    ⟨0, [⟨79,367⟩]⟩, ⟨0, [⟨75,367⟩]⟩,
    ⟨0, [⟨72,368⟩]⟩, ⟨0, [⟨68,368⟩]⟩,
    ⟨0, [⟨64,368⟩]⟩, ⟨0, [⟨60,368⟩]⟩,
    ⟨0, [⟨57,368⟩]⟩, ⟨0, [⟨53,368⟩]⟩,
    ⟨0, [⟨50,368⟩]⟩, ⟨0, [⟨47,367⟩]⟩,
    ⟨0, [⟨43,367⟩]⟩, ⟨0, [⟨40,366⟩]⟩,
    ⟨0, [⟨37,365⟩]⟩, ⟨0, [⟨34,365⟩]⟩,
    ⟨0, [⟨31,364⟩]⟩, ⟨0, [⟨28,363⟩]⟩,
    ⟨0, [⟨26,362⟩]⟩, ⟨0, [⟨23,360⟩]⟩,
    ⟨0, [⟨21,359⟩]⟩,
    ⟨0, [⟨19,358⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_128 : Segment quarter 50 128 160 12498 :=
  Segment.checked 128 160 12498 [
    ⟨0, [⟨16,356⟩]⟩, ⟨0, [⟨14,355⟩]⟩,
    ⟨0, [⟨13,353⟩]⟩, ⟨0, [⟨11,351⟩]⟩,
    ⟨0, [⟨10,349⟩]⟩, ⟨0, [⟨9,347⟩]⟩,
    ⟨0, [⟨8,345⟩]⟩, ⟨0, [⟨8,343⟩]⟩,
    ⟨0, [⟨8,341⟩]⟩, ⟨0, [⟨8,338⟩]⟩,
    ⟨32, [⟨8,336⟩]⟩, ⟨51, [⟨8,333⟩]⟩,
    ⟨64, [⟨8,331⟩]⟩, ⟨75, [⟨7,328⟩]⟩,
    ⟨84, [⟨6,325⟩]⟩, ⟨93, [⟨4,322⟩]⟩,
    ⟨100, [⟨0,319⟩]⟩, ⟨107, [⟨0,315⟩]⟩,
    ⟨113, [⟨0,312⟩]⟩, ⟨118, [⟨0,309⟩]⟩,
    ⟨123, [⟨0,305⟩]⟩, ⟨128, [⟨0,301⟩]⟩,
    ⟨132, [⟨0,298⟩]⟩, ⟨136, [⟨0,294⟩]⟩,
    ⟨140, [⟨0,290⟩]⟩, ⟨143, [⟨0,285⟩]⟩,
    ⟨146, [⟨0,281⟩]⟩, ⟨148, [⟨0,277⟩]⟩,
    ⟨150, [⟨0,272⟩]⟩, ⟨152, [⟨0,268⟩]⟩,
    ⟨154, [⟨0,263⟩]⟩,
    ⟨155, [⟨0,258⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_160 : Segment quarter 50 160 192 7046 :=
  Segment.checked 160 192 7046 [
    ⟨156, [⟨0,253⟩]⟩, ⟨156, [⟨0,248⟩]⟩,
    ⟨156, [⟨0,242⟩]⟩, ⟨156, [⟨0,237⟩]⟩,
    ⟨155, [⟨0,231⟩]⟩, ⟨154, [⟨0,225⟩]⟩,
    ⟨153, [⟨0,219⟩]⟩, ⟨151, [⟨0,213⟩]⟩,
    ⟨149, [⟨0,206⟩]⟩, ⟨146, [⟨0,199⟩]⟩,
    ⟨143, [⟨0,192⟩]⟩, ⟨140, [⟨0,185⟩]⟩,
    ⟨136, [⟨0,177⟩]⟩, ⟨131, [⟨0,169⟩]⟩,
    ⟨126, [⟨0,161⟩]⟩, ⟨121, [⟨0,152⟩]⟩,
    ⟨115, [⟨0,142⟩]⟩, ⟨108, [⟨0,132⟩]⟩,
    ⟨100, [⟨0,121⟩]⟩, ⟨91, [⟨0,109⟩]⟩,
    ⟨81, [⟨0,95⟩]⟩, ⟨68, [⟨0,79⟩]⟩,
    ⟨52, [⟨0,60⟩]⟩, ⟨27, [⟨0,28⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_192 : Segment quarter 50 192 224 0 :=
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
theorem segment050_224 : Segment quarter 50 224 256 0 :=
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
theorem segment050_256 : Segment quarter 50 256 288 0 :=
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
theorem segment050_288 : Segment quarter 50 288 320 4863 :=
  Segment.checked 288 320 4863 [
    ⟨27, []⟩, ⟨40, [⟨0,38⟩]⟩,
    ⟨49, [⟨0,55⟩]⟩, ⟨55, [⟨0,67⟩]⟩,
    ⟨60, [⟨0,77⟩]⟩, ⟨64, [⟨0,85⟩]⟩,
    ⟨67, [⟨0,93⟩]⟩, ⟨69, [⟨0,100⟩]⟩,
    ⟨70, [⟨0,107⟩]⟩, ⟨70, [⟨0,113⟩]⟩,
    ⟨69, [⟨3,118⟩]⟩, ⟨67, [⟨8,124⟩]⟩,
    ⟨65, [⟨11,129⟩]⟩, ⟨61, [⟨12,133⟩]⟩,
    ⟨57, [⟨13,138⟩]⟩, ⟨51, [⟨13,142⟩]⟩,
    ⟨44, [⟨13,146⟩]⟩, ⟨33, [⟨13,150⟩]⟩,
    ⟨16, [⟨13,153⟩]⟩, ⟨0, [⟨13,156⟩]⟩,
    ⟨0, [⟨13,160⟩]⟩, ⟨0, [⟨13,162⟩]⟩,
    ⟨0, [⟨13,165⟩]⟩, ⟨0, [⟨14,167⟩]⟩,
    ⟨0, [⟨15,170⟩]⟩, ⟨0, [⟨17,172⟩]⟩,
    ⟨0, [⟨19,173⟩]⟩, ⟨0, [⟨21,175⟩]⟩,
    ⟨0, [⟨24,176⟩]⟩, ⟨0, [⟨27,178⟩]⟩,
    ⟨0, [⟨30,179⟩]⟩,
    ⟨0, [⟨34,180⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_320 : Segment quarter 50 320 352 1265 :=
  Segment.checked 320 352 1265 [
    ⟨0, [⟨38,180⟩]⟩, ⟨0, [⟨42,181⟩]⟩,
    ⟨0, [⟨46,180⟩]⟩, ⟨0, [⟨51,180⟩]⟩,
    ⟨0, [⟨56,179⟩]⟩, ⟨0, [⟨62,178⟩]⟩,
    ⟨0, [⟨68,176⟩]⟩, ⟨0, [⟨74,174⟩]⟩,
    ⟨0, [⟨81,171⟩]⟩, ⟨0, [⟨89,167⟩]⟩,
    ⟨0, [⟨99,162⟩]⟩, ⟨0, [⟨111,154⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_352 : Segment quarter 50 352 384 0 :=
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
theorem segment050_384 : Segment quarter 50 384 416 9591 :=
  Segment.checked 384 416 9591 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨32, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨95, [⟨0,109⟩]⟩,
    ⟨108, [⟨0,124⟩]⟩, ⟨119, [⟨0,138⟩]⟩,
    ⟨130, [⟨0,150⟩]⟩, ⟨139, [⟨0,161⟩]⟩,
    ⟨148, [⟨0,172⟩]⟩, ⟨157, [⟨0,182⟩]⟩,
    ⟨164, [⟨0,192⟩]⟩, ⟨172, [⟨0,201⟩]⟩,
    ⟨178, [⟨0,209⟩]⟩, ⟨185, [⟨0,218⟩]⟩,
    ⟨191, [⟨0,226⟩]⟩, ⟨197, [⟨0,234⟩]⟩,
    ⟨202, [⟨0,241⟩]⟩, ⟨207, [⟨0,248⟩]⟩,
    ⟨212, [⟨0,255⟩]⟩, ⟨216, [⟨0,262⟩]⟩,
    ⟨220, [⟨0,269⟩]⟩, ⟨224, [⟨0,276⟩]⟩,
    ⟨228, [⟨0,282⟩]⟩, ⟨231, [⟨0,288⟩]⟩,
    ⟨234, [⟨0,294⟩]⟩,
    ⟨237, [⟨0,300⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_416 : Segment quarter 50 416 448 19908 :=
  Segment.checked 416 448 19908 [
    ⟨240, [⟨0,306⟩]⟩, ⟨242, [⟨0,312⟩]⟩,
    ⟨245, [⟨0,318⟩]⟩, ⟨246, [⟨0,323⟩]⟩,
    ⟨248, [⟨0,329⟩]⟩, ⟨250, [⟨0,334⟩]⟩,
    ⟨251, [⟨0,339⟩]⟩, ⟨252, [⟨0,344⟩]⟩,
    ⟨253, [⟨0,349⟩]⟩, ⟨253, [⟨0,354⟩]⟩,
    ⟨254, [⟨0,359⟩]⟩, ⟨254, [⟨0,364⟩]⟩,
    ⟨253, [⟨0,368⟩]⟩, ⟨253, [⟨0,373⟩]⟩,
    ⟨252, [⟨0,378⟩]⟩, ⟨251, [⟨0,382⟩]⟩,
    ⟨250, [⟨0,386⟩]⟩, ⟨249, [⟨0,391⟩]⟩,
    ⟨247, [⟨0,395⟩]⟩, ⟨245, [⟨0,399⟩]⟩,
    ⟨243, [⟨0,403⟩]⟩, ⟨241, [⟨0,407⟩]⟩,
    ⟨239, [⟨0,410⟩]⟩, ⟨237, [⟨0,414⟩]⟩,
    ⟨234, [⟨0,418⟩]⟩, ⟨231, [⟨0,422⟩]⟩,
    ⟨228, [⟨0,425⟩]⟩, ⟨225, [⟨0,428⟩]⟩,
    ⟨222, [⟨0,432⟩]⟩, ⟨218, [⟨0,435⟩]⟩,
    ⟨214, [⟨0,438⟩]⟩,
    ⟨211, [⟨0,442⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_448 : Segment quarter 50 448 480 18909 :=
  Segment.checked 448 480 18909 [
    ⟨207, [⟨0,445⟩]⟩, ⟨202, [⟨0,448⟩]⟩,
    ⟨198, [⟨0,450⟩]⟩, ⟨194, [⟨0,453⟩]⟩,
    ⟨189, [⟨0,456⟩]⟩, ⟨184, [⟨0,459⟩]⟩,
    ⟨179, [⟨0,461⟩]⟩, ⟨174, [⟨0,464⟩]⟩,
    ⟨169, [⟨0,466⟩]⟩, ⟨164, [⟨0,469⟩]⟩,
    ⟨158, [⟨0,471⟩]⟩, ⟨152, [⟨0,473⟩]⟩,
    ⟨147, [⟨0,475⟩]⟩, ⟨141, [⟨0,477⟩]⟩,
    ⟨135, [⟨0,479⟩]⟩, ⟨129, [⟨0,481⟩]⟩,
    ⟨122, [⟨0,483⟩]⟩, ⟨116, [⟨0,485⟩]⟩,
    ⟨109, [⟨0,486⟩]⟩, ⟨102, [⟨0,488⟩]⟩,
    ⟨95, [⟨0,490⟩]⟩, ⟨88, [⟨0,491⟩]⟩,
    ⟨81, [⟨5,492⟩]⟩, ⟨73, [⟨11,494⟩]⟩,
    ⟨65, [⟨14,495⟩]⟩, ⟨57, [⟨16,496⟩]⟩,
    ⟨48, [⟨17,497⟩]⟩, ⟨38, [⟨17,498⟩]⟩,
    ⟨25, [⟨18,499⟩]⟩, ⟨0, [⟨18,500⟩]⟩,
    ⟨0, [⟨19,500⟩]⟩,
    ⟨0, [⟨19,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment050_480 : Segment quarter 50 480 512 16929 :=
  Segment.checked 480 512 16929 [
    ⟨0, [⟨20,501⟩]⟩, ⟨0, [⟨22,502⟩]⟩,
    ⟨0, [⟨23,502⟩]⟩, ⟨0, [⟨25,503⟩]⟩,
    ⟨0, [⟨28,503⟩]⟩, ⟨0, [⟨30,503⟩]⟩,
    ⟨0, [⟨34,503⟩]⟩, ⟨0, [⟨37,503⟩]⟩,
    ⟨0, [⟨41,503⟩]⟩, ⟨0, [⟨45,503⟩]⟩,
    ⟨0, [⟨50,502⟩]⟩, ⟨0, [⟨55,502⟩]⟩,
    ⟨0, [⟨60,501⟩]⟩, ⟨25, [⟨65,501⟩]⟩,
    ⟨38, [⟨70,500⟩]⟩, ⟨48, [⟨0,24⟩, ⟨75,500⟩]⟩,
    ⟨57, [⟨0,35⟩, ⟨79,499⟩]⟩, ⟨66, [⟨0,43⟩, ⟨83,498⟩]⟩,
    ⟨74, [⟨0,51⟩, ⟨87,497⟩]⟩, ⟨82, [⟨0,58⟩, ⟨90,496⟩]⟩,
    ⟨89, [⟨0,65⟩, ⟨92,495⟩]⟩, ⟨97, [⟨0,73⟩, ⟨92,494⟩]⟩,
    ⟨104, [⟨0,83⟩, ⟨90,96⟩, ⟨96,493⟩]⟩, ⟨111, [⟨0,72⟩, ⟨72,96⟩, ⟨96,144⟩, ⟨144,491⟩]⟩,
    ⟨118, [⟨0,96⟩, ⟨96,144⟩, ⟨144,490⟩]⟩, ⟨125, [⟨0,96⟩, ⟨96,144⟩, ⟨144,488⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,144⟩, ⟨144,487⟩]⟩, ⟨138, [⟨0,96⟩, ⟨96,144⟩, ⟨144,485⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,484⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,482⟩]⟩,
    ⟨157, [⟨0,96⟩, ⟨96,144⟩, ⟨144,480⟩]⟩,
    ⟨164, [⟨0,144⟩, ⟨144,478⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row050 : Segment quarter 50 0 512 147814 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment050_000 segment050_032) (Segment.join segment050_064 segment050_096)) (Segment.join (Segment.join segment050_128 segment050_160) (Segment.join segment050_192 segment050_224))) (Segment.join (Segment.join (Segment.join segment050_256 segment050_288) (Segment.join segment050_320 segment050_352)) (Segment.join (Segment.join segment050_384 segment050_416) (Segment.join segment050_448 segment050_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_000 : Segment quarter 51 0 32 21578 :=
  Segment.checked 0 32 21578 [
    ⟨173, [⟨0,144⟩, ⟨144,475⟩]⟩, ⟨178, [⟨0,144⟩, ⟨144,473⟩]⟩,
    ⟨184, [⟨0,96⟩, ⟨96,192⟩, ⟨192,471⟩]⟩, ⟨190, [⟨0,96⟩, ⟨96,192⟩, ⟨192,469⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,415⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,398⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,394⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,386⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,382⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_032 : Segment quarter 51 32 64 18255 :=
  Segment.checked 32 64 18255 [
    ⟨286, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,349⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨281, [⟨0,312⟩, ⟨312,332⟩]⟩,
    ⟨279, [⟨0,312⟩, ⟨312,327⟩]⟩, ⟨277, [⟨0,312⟩, ⟨312,322⟩]⟩,
    ⟨275, [⟨0,312⟩, ⟨312,318⟩]⟩, ⟨273, [⟨0,288⟩, ⟨288,313⟩]⟩,
    ⟨271, [⟨0,308⟩]⟩, ⟨268, [⟨0,303⟩]⟩,
    ⟨265, [⟨0,298⟩]⟩, ⟨262, [⟨0,293⟩]⟩,
    ⟨259, [⟨0,288⟩]⟩, ⟨255, [⟨0,283⟩]⟩,
    ⟨251, [⟨0,277⟩]⟩, ⟨247, [⟨0,272⟩]⟩,
    ⟨243, [⟨0,266⟩]⟩, ⟨239, [⟨0,261⟩]⟩,
    ⟨234, [⟨0,255⟩]⟩, ⟨230, [⟨0,249⟩]⟩,
    ⟨225, [⟨0,244⟩]⟩, ⟨219, [⟨0,238⟩]⟩,
    ⟨214, [⟨0,231⟩]⟩,
    ⟨208, [⟨0,225⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_064 : Segment quarter 51 64 96 7495 :=
  Segment.checked 64 96 7495 [
    ⟨202, [⟨0,219⟩]⟩, ⟨196, [⟨0,212⟩]⟩,
    ⟨190, [⟨0,205⟩]⟩, ⟨183, [⟨0,198⟩]⟩,
    ⟨176, [⟨0,191⟩]⟩, ⟨168, [⟨0,183⟩]⟩,
    ⟨161, [⟨0,175⟩]⟩, ⟨152, [⟨0,167⟩]⟩,
    ⟨144, [⟨0,158⟩]⟩, ⟨135, [⟨0,148⟩]⟩,
    ⟨125, [⟨0,138⟩]⟩, ⟨115, [⟨0,127⟩]⟩,
    ⟨104, [⟨0,115⟩]⟩, ⟨91, [⟨0,102⟩]⟩,
    ⟨77, [⟨0,86⟩, ⟨242,284⟩]⟩, ⟨60, [⟨0,67⟩, ⟨230,294⟩]⟩,
    ⟨36, [⟨0,39⟩, ⟨221,302⟩]⟩, ⟨0, [⟨212,308⟩]⟩,
    ⟨0, [⟨205,313⟩]⟩, ⟨0, [⟨198,318⟩]⟩,
    ⟨0, [⟨192,322⟩]⟩, ⟨0, [⟨186,326⟩]⟩,
    ⟨0, [⟨180,330⟩]⟩, ⟨0, [⟨174,333⟩]⟩,
    ⟨0, [⟨169,337⟩]⟩, ⟨0, [⟨163,339⟩]⟩,
    ⟨0, [⟨158,342⟩]⟩, ⟨0, [⟨153,345⟩]⟩,
    ⟨0, [⟨148,347⟩]⟩, ⟨0, [⟨143,349⟩]⟩,
    ⟨0, [⟨138,352⟩]⟩,
    ⟨0, [⟨133,354⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_096 : Segment quarter 51 96 128 9547 :=
  Segment.checked 96 128 9547 [
    ⟨0, [⟨128,355⟩]⟩, ⟨0, [⟨124,357⟩]⟩,
    ⟨0, [⟨119,359⟩]⟩, ⟨0, [⟨115,360⟩]⟩,
    ⟨0, [⟨110,362⟩]⟩, ⟨0, [⟨106,363⟩]⟩,
    ⟨0, [⟨101,364⟩]⟩, ⟨0, [⟨97,365⟩]⟩,
    ⟨0, [⟨93,366⟩]⟩, ⟨0, [⟨89,367⟩]⟩,
    ⟨0, [⟨85,368⟩]⟩, ⟨0, [⟨81,368⟩]⟩,
    ⟨0, [⟨77,369⟩]⟩, ⟨0, [⟨73,369⟩]⟩,
    ⟨0, [⟨69,369⟩]⟩, ⟨0, [⟨65,370⟩]⟩,
    ⟨0, [⟨62,370⟩]⟩, ⟨0, [⟨58,370⟩]⟩,
    ⟨0, [⟨54,369⟩]⟩, ⟨0, [⟨51,369⟩]⟩,
    ⟨0, [⟨48,369⟩]⟩, ⟨0, [⟨44,368⟩]⟩,
    ⟨0, [⟨41,368⟩]⟩, ⟨0, [⟨38,367⟩]⟩,
    ⟨0, [⟨35,366⟩]⟩, ⟨0, [⟨32,365⟩]⟩,
    ⟨0, [⟨29,364⟩]⟩, ⟨0, [⟨27,363⟩]⟩,
    ⟨0, [⟨24,362⟩]⟩, ⟨0, [⟨22,361⟩]⟩,
    ⟨0, [⟨19,360⟩]⟩,
    ⟨0, [⟨17,358⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_128 : Segment quarter 51 128 160 12607 :=
  Segment.checked 128 160 12607 [
    ⟨0, [⟨15,357⟩]⟩, ⟨0, [⟨13,355⟩]⟩,
    ⟨0, [⟨12,353⟩]⟩, ⟨0, [⟨10,352⟩]⟩,
    ⟨0, [⟨9,350⟩]⟩, ⟨0, [⟨9,348⟩]⟩,
    ⟨0, [⟨8,345⟩]⟩, ⟨0, [⟨8,343⟩]⟩,
    ⟨0, [⟨8,341⟩]⟩, ⟨22, [⟨8,338⟩]⟩,
    ⟨45, [⟨8,336⟩]⟩, ⟨60, [⟨8,333⟩]⟩,
    ⟨72, [⟨7,330⟩]⟩, ⟨82, [⟨6,327⟩]⟩,
    ⟨90, [⟨5,324⟩]⟩, ⟨98, [⟨0,321⟩]⟩,
    ⟨105, [⟨0,318⟩]⟩, ⟨111, [⟨0,315⟩]⟩,
    ⟨117, [⟨0,311⟩]⟩, ⟨122, [⟨0,308⟩]⟩,
    ⟨127, [⟨0,304⟩]⟩, ⟨131, [⟨0,301⟩]⟩,
    ⟨135, [⟨0,297⟩]⟩, ⟨139, [⟨0,293⟩]⟩,
    ⟨142, [⟨0,289⟩]⟩, ⟨145, [⟨0,284⟩]⟩,
    ⟨148, [⟨0,280⟩]⟩, ⟨150, [⟨0,276⟩]⟩,
    ⟨152, [⟨0,271⟩]⟩, ⟨154, [⟨0,266⟩]⟩,
    ⟨155, [⟨0,261⟩]⟩,
    ⟨156, [⟨0,256⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_160 : Segment quarter 51 160 192 6875 :=
  Segment.checked 160 192 6875 [
    ⟨157, [⟨0,251⟩]⟩, ⟨157, [⟨0,246⟩]⟩,
    ⟨157, [⟨0,241⟩]⟩, ⟨156, [⟨0,235⟩]⟩,
    ⟨156, [⟨0,229⟩]⟩, ⟨154, [⟨0,223⟩]⟩,
    ⟨153, [⟨0,217⟩]⟩, ⟨151, [⟨0,210⟩]⟩,
    ⟨148, [⟨0,204⟩]⟩, ⟨145, [⟨0,197⟩]⟩,
    ⟨142, [⟨0,190⟩]⟩, ⟨138, [⟨0,182⟩]⟩,
    ⟨134, [⟨0,174⟩]⟩, ⟨130, [⟨0,166⟩]⟩,
    ⟨125, [⟨0,157⟩]⟩, ⟨119, [⟨0,148⟩]⟩,
    ⟨112, [⟨0,139⟩]⟩, ⟨105, [⟨0,128⟩]⟩,
    ⟨97, [⟨0,117⟩]⟩, ⟨87, [⟨0,104⟩]⟩,
    ⟨76, [⟨0,89⟩]⟩, ⟨63, [⟨0,72⟩]⟩,
    ⟨44, [⟨0,50⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_192 : Segment quarter 51 192 224 0 :=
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
theorem segment051_224 : Segment quarter 51 224 256 0 :=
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
theorem segment051_256 : Segment quarter 51 256 288 12 :=
  Segment.checked 256 288 12 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨12, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_288 : Segment quarter 51 288 320 4840 :=
  Segment.checked 288 320 4840 [
    ⟨32, [⟨0,19⟩]⟩, ⟨43, [⟨0,45⟩]⟩,
    ⟨51, [⟨0,59⟩]⟩, ⟨57, [⟨0,70⟩]⟩,
    ⟨61, [⟨0,80⟩]⟩, ⟨65, [⟨0,88⟩]⟩,
    ⟨67, [⟨0,95⟩]⟩, ⟨69, [⟨0,102⟩]⟩,
    ⟨70, [⟨0,109⟩]⟩, ⟨69, [⟨0,114⟩]⟩,
    ⟨67, [⟨8,120⟩]⟩, ⟨65, [⟨10,125⟩]⟩,
    ⟨62, [⟨12,130⟩]⟩, ⟨58, [⟨13,134⟩]⟩,
    ⟨53, [⟨13,139⟩]⟩, ⟨46, [⟨13,143⟩]⟩,
    ⟨37, [⟨13,146⟩]⟩, ⟨23, [⟨13,150⟩]⟩,
    ⟨0, [⟨13,153⟩]⟩, ⟨0, [⟨13,157⟩]⟩,
    ⟨0, [⟨13,159⟩]⟩, ⟨0, [⟨13,162⟩]⟩,
    ⟨0, [⟨14,165⟩]⟩, ⟨0, [⟨15,167⟩]⟩,
    ⟨0, [⟨16,169⟩]⟩, ⟨0, [⟨18,171⟩]⟩,
    ⟨0, [⟨20,172⟩]⟩, ⟨0, [⟨23,174⟩]⟩,
    ⟨0, [⟨26,175⟩]⟩, ⟨0, [⟨29,176⟩]⟩,
    ⟨0, [⟨33,177⟩]⟩,
    ⟨0, [⟨37,178⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_320 : Segment quarter 51 320 352 1116 :=
  Segment.checked 320 352 1116 [
    ⟨0, [⟨41,178⟩]⟩, ⟨0, [⟨45,178⟩]⟩,
    ⟨0, [⟨50,178⟩]⟩, ⟨0, [⟨55,177⟩]⟩,
    ⟨0, [⟨61,176⟩]⟩, ⟨0, [⟨66,174⟩]⟩,
    ⟨0, [⟨73,172⟩]⟩, ⟨0, [⟨80,169⟩]⟩,
    ⟨0, [⟨88,166⟩]⟩, ⟨0, [⟨97,160⟩]⟩,
    ⟨0, [⟨109,153⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_352 : Segment quarter 51 352 384 0 :=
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
theorem segment051_384 : Segment quarter 51 384 416 9796 :=
  Segment.checked 384 416 9796 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨69, [⟨0,79⟩]⟩,
    ⟨86, [⟨0,99⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨113, [⟨0,130⟩]⟩, ⟨124, [⟨0,143⟩]⟩,
    ⟨134, [⟨0,155⟩]⟩, ⟨143, [⟨0,166⟩]⟩,
    ⟨152, [⟨0,176⟩]⟩, ⟨160, [⟨0,186⟩]⟩,
    ⟨167, [⟨0,195⟩]⟩, ⟨174, [⟨0,204⟩]⟩,
    ⟨181, [⟨0,213⟩]⟩, ⟨187, [⟨0,221⟩]⟩,
    ⟨193, [⟨0,229⟩]⟩, ⟨199, [⟨0,237⟩]⟩,
    ⟨204, [⟨0,244⟩]⟩, ⟨209, [⟨0,251⟩]⟩,
    ⟨213, [⟨0,258⟩]⟩, ⟨218, [⟨0,265⟩]⟩,
    ⟨222, [⟨0,272⟩]⟩, ⟨226, [⟨0,278⟩]⟩,
    ⟨229, [⟨0,285⟩]⟩, ⟨232, [⟨0,291⟩]⟩,
    ⟨235, [⟨0,297⟩]⟩,
    ⟨238, [⟨0,303⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_416 : Segment quarter 51 416 448 19931 :=
  Segment.checked 416 448 19931 [
    ⟨241, [⟨0,309⟩]⟩, ⟨243, [⟨0,314⟩]⟩,
    ⟨245, [⟨0,320⟩]⟩, ⟨247, [⟨0,325⟩]⟩,
    ⟨249, [⟨0,331⟩]⟩, ⟨250, [⟨0,336⟩]⟩,
    ⟨251, [⟨0,341⟩]⟩, ⟨252, [⟨0,346⟩]⟩,
    ⟨253, [⟨0,351⟩]⟩, ⟨253, [⟨0,356⟩]⟩,
    ⟨253, [⟨0,361⟩]⟩, ⟨253, [⟨0,366⟩]⟩,
    ⟨253, [⟨0,370⟩]⟩, ⟨252, [⟨0,375⟩]⟩,
    ⟨251, [⟨0,379⟩]⟩, ⟨250, [⟨0,384⟩]⟩,
    ⟨249, [⟨0,388⟩]⟩, ⟨247, [⟨0,392⟩]⟩,
    ⟨246, [⟨0,396⟩]⟩, ⟨244, [⟨0,400⟩]⟩,
    ⟨242, [⟨0,404⟩]⟩, ⟨240, [⟨0,408⟩]⟩,
    ⟨237, [⟨0,412⟩]⟩, ⟨235, [⟨0,416⟩]⟩,
    ⟨232, [⟨0,419⟩]⟩, ⟨229, [⟨0,423⟩]⟩,
    ⟨226, [⟨0,426⟩]⟩, ⟨223, [⟨0,430⟩]⟩,
    ⟨219, [⟨0,433⟩]⟩, ⟨216, [⟨0,436⟩]⟩,
    ⟨212, [⟨0,440⟩]⟩,
    ⟨208, [⟨0,443⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_448 : Segment quarter 51 448 480 18796 :=
  Segment.checked 448 480 18796 [
    ⟨204, [⟨0,446⟩]⟩, ⟨200, [⟨0,449⟩]⟩,
    ⟨195, [⟨0,452⟩]⟩, ⟨191, [⟨0,454⟩]⟩,
    ⟨186, [⟨0,457⟩]⟩, ⟨181, [⟨0,460⟩]⟩,
    ⟨176, [⟨0,462⟩]⟩, ⟨171, [⟨0,465⟩]⟩,
    ⟨166, [⟨0,467⟩]⟩, ⟨160, [⟨0,469⟩]⟩,
    ⟨155, [⟨0,472⟩]⟩, ⟨149, [⟨0,474⟩]⟩,
    ⟨143, [⟨0,476⟩]⟩, ⟨137, [⟨0,478⟩]⟩,
    ⟨131, [⟨0,480⟩]⟩, ⟨125, [⟨0,482⟩]⟩,
    ⟨118, [⟨0,484⟩]⟩, ⟨112, [⟨0,485⟩]⟩,
    ⟨105, [⟨0,487⟩]⟩, ⟨98, [⟨0,488⟩]⟩,
    ⟨91, [⟨0,490⟩]⟩, ⟨84, [⟨0,491⟩]⟩,
    ⟨76, [⟨9,493⟩]⟩, ⟨68, [⟨13,494⟩]⟩,
    ⟨60, [⟨15,495⟩]⟩, ⟨51, [⟨16,496⟩]⟩,
    ⟨41, [⟨17,497⟩]⟩, ⟨30, [⟨17,498⟩]⟩,
    ⟨13, [⟨18,499⟩]⟩, ⟨0, [⟨18,500⟩]⟩,
    ⟨0, [⟨19,500⟩]⟩,
    ⟨0, [⟨20,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment051_480 : Segment quarter 51 480 512 17010 :=
  Segment.checked 480 512 17010 [
    ⟨0, [⟨21,501⟩]⟩, ⟨0, [⟨22,502⟩]⟩,
    ⟨0, [⟨24,502⟩]⟩, ⟨0, [⟨26,502⟩]⟩,
    ⟨0, [⟨29,503⟩]⟩, ⟨0, [⟨32,503⟩]⟩,
    ⟨0, [⟨35,503⟩]⟩, ⟨0, [⟨39,503⟩]⟩,
    ⟨0, [⟨43,502⟩]⟩, ⟨0, [⟨48,502⟩]⟩,
    ⟨0, [⟨52,502⟩]⟩, ⟨0, [⟨57,501⟩]⟩,
    ⟨15, [⟨62,501⟩]⟩, ⟨31, [⟨67,500⟩]⟩,
    ⟨42, [⟨0,16⟩, ⟨72,500⟩]⟩, ⟨52, [⟨0,30⟩, ⟨77,499⟩]⟩,
    ⟨61, [⟨0,39⟩, ⟨81,498⟩]⟩, ⟨70, [⟨0,47⟩, ⟨85,497⟩]⟩,
    ⟨78, [⟨0,55⟩, ⟨89,496⟩]⟩, ⟨85, [⟨0,62⟩, ⟨92,495⟩]⟩,
    ⟨93, [⟨0,69⟩, ⟨93,494⟩]⟩, ⟨100, [⟨0,77⟩, ⟨93,493⟩]⟩,
    ⟨108, [⟨0,84⟩, ⟨84,90⟩, ⟨90,96⟩, ⟨96,492⟩]⟩, ⟨115, [⟨0,48⟩, ⟨48,96⟩, ⟨96,144⟩, ⟨144,490⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,144⟩, ⟨144,489⟩]⟩, ⟨128, [⟨0,96⟩, ⟨96,144⟩, ⟨144,487⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩, ⟨142, [⟨0,96⟩, ⟨96,144⟩, ⟨144,484⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,483⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,481⟩]⟩,
    ⟨161, [⟨0,144⟩, ⟨144,479⟩]⟩,
    ⟨167, [⟨0,144⟩, ⟨144,477⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row051 : Segment quarter 51 0 512 147858 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment051_000 segment051_032) (Segment.join segment051_064 segment051_096)) (Segment.join (Segment.join segment051_128 segment051_160) (Segment.join segment051_192 segment051_224))) (Segment.join (Segment.join (Segment.join segment051_256 segment051_288) (Segment.join segment051_320 segment051_352)) (Segment.join (Segment.join segment051_384 segment051_416) (Segment.join segment051_448 segment051_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_000 : Segment quarter 52 0 32 21579 :=
  Segment.checked 0 32 21579 [
    ⟨175, [⟨0,144⟩, ⟨144,474⟩]⟩, ⟨181, [⟨0,144⟩, ⟨144,472⟩]⟩,
    ⟨187, [⟨0,96⟩, ⟨96,192⟩, ⟨192,470⟩]⟩, ⟨192, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨198, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,413⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,392⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,388⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,384⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,380⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_032 : Segment quarter 52 32 64 18139 :=
  Segment.checked 32 64 18139 [
    ⟨286, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,351⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨282, [⟨0,312⟩, ⟨312,334⟩]⟩, ⟨280, [⟨0,312⟩, ⟨312,329⟩]⟩,
    ⟨279, [⟨0,312⟩, ⟨312,324⟩]⟩, ⟨277, [⟨0,312⟩, ⟨312,320⟩]⟩,
    ⟨274, [⟨0,288⟩, ⟨288,315⟩]⟩, ⟨272, [⟨0,310⟩]⟩,
    ⟨269, [⟨0,305⟩]⟩, ⟨267, [⟨0,300⟩]⟩,
    ⟨264, [⟨0,295⟩]⟩, ⟨261, [⟨0,290⟩]⟩,
    ⟨257, [⟨0,285⟩]⟩, ⟨254, [⟨0,280⟩]⟩,
    ⟨250, [⟨0,275⟩]⟩, ⟨246, [⟨0,269⟩]⟩,
    ⟨241, [⟨0,264⟩]⟩, ⟨237, [⟨0,258⟩]⟩,
    ⟨232, [⟨0,252⟩]⟩, ⟨227, [⟨0,247⟩]⟩,
    ⟨222, [⟨0,241⟩]⟩, ⟨217, [⟨0,235⟩]⟩,
    ⟨211, [⟨0,228⟩]⟩,
    ⟨206, [⟨0,222⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_064 : Segment quarter 52 64 96 7541 :=
  Segment.checked 64 96 7541 [
    ⟨200, [⟨0,216⟩]⟩, ⟨193, [⟨0,209⟩]⟩,
    ⟨187, [⟨0,202⟩]⟩, ⟨180, [⟨0,195⟩]⟩,
    ⟨173, [⟨0,187⟩]⟩, ⟨165, [⟨0,180⟩]⟩,
    ⟨157, [⟨0,171⟩]⟩, ⟨149, [⟨0,163⟩]⟩,
    ⟨140, [⟨0,154⟩]⟩, ⟨131, [⟨0,144⟩]⟩,
    ⟨121, [⟨0,134⟩]⟩, ⟨110, [⟨0,122⟩]⟩,
    ⟨99, [⟨0,110⟩]⟩, ⟨86, [⟨0,96⟩, ⟨243,285⟩]⟩,
    ⟨70, [⟨0,79⟩, ⟨231,295⟩]⟩, ⟨51, [⟨0,57⟩, ⟨222,303⟩]⟩,
    ⟨20, [⟨0,19⟩, ⟨214,309⟩]⟩, ⟨0, [⟨206,314⟩]⟩,
    ⟨0, [⟨200,319⟩]⟩, ⟨0, [⟨193,323⟩]⟩,
    ⟨0, [⟨187,327⟩]⟩, ⟨0, [⟨181,331⟩]⟩,
    ⟨0, [⟨176,334⟩]⟩, ⟨0, [⟨170,337⟩]⟩,
    ⟨0, [⟨165,340⟩]⟩, ⟨0, [⟨159,343⟩]⟩,
    ⟨0, [⟨154,346⟩]⟩, ⟨0, [⟨149,348⟩]⟩,
    ⟨0, [⟨144,350⟩]⟩, ⟨0, [⟨139,353⟩]⟩,
    ⟨0, [⟨134,355⟩]⟩,
    ⟨0, [⟨130,356⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_096 : Segment quarter 52 96 128 9677 :=
  Segment.checked 96 128 9677 [
    ⟨0, [⟨125,358⟩]⟩, ⟨0, [⟨120,360⟩]⟩,
    ⟨0, [⟨116,361⟩]⟩, ⟨0, [⟨111,363⟩]⟩,
    ⟨0, [⟨107,364⟩]⟩, ⟨0, [⟨103,365⟩]⟩,
    ⟨0, [⟨98,366⟩]⟩, ⟨0, [⟨94,367⟩]⟩,
    ⟨0, [⟨90,368⟩]⟩, ⟨0, [⟨86,369⟩]⟩,
    ⟨0, [⟨82,369⟩]⟩, ⟨0, [⟨78,370⟩]⟩,
    ⟨0, [⟨74,370⟩]⟩, ⟨0, [⟨70,371⟩]⟩,
    ⟨0, [⟨66,371⟩]⟩, ⟨0, [⟨63,371⟩]⟩,
    ⟨0, [⟨59,371⟩]⟩, ⟨0, [⟨55,371⟩]⟩,
    ⟨0, [⟨52,371⟩]⟩, ⟨0, [⟨49,370⟩]⟩,
    ⟨0, [⟨45,370⟩]⟩, ⟨0, [⟨42,369⟩]⟩,
    ⟨0, [⟨39,369⟩]⟩, ⟨0, [⟨36,368⟩]⟩,
    ⟨0, [⟨33,367⟩]⟩, ⟨0, [⟨30,366⟩]⟩,
    ⟨0, [⟨27,365⟩]⟩, ⟨0, [⟨25,364⟩]⟩,
    ⟨0, [⟨22,363⟩]⟩, ⟨0, [⟨20,362⟩]⟩,
    ⟨0, [⟨18,360⟩]⟩,
    ⟨0, [⟨16,359⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_128 : Segment quarter 52 128 160 12703 :=
  Segment.checked 128 160 12703 [
    ⟨0, [⟨14,357⟩]⟩, ⟨0, [⟨12,355⟩]⟩,
    ⟨0, [⟨11,354⟩]⟩, ⟨0, [⟨10,352⟩]⟩,
    ⟨0, [⟨9,350⟩]⟩, ⟨0, [⟨8,348⟩]⟩,
    ⟨0, [⟨8,346⟩]⟩, ⟨0, [⟨8,343⟩]⟩,
    ⟨0, [⟨8,341⟩]⟩, ⟨39, [⟨8,338⟩]⟩,
    ⟨56, [⟨8,336⟩]⟩, ⟨68, [⟨7,333⟩]⟩,
    ⟨78, [⟨7,330⟩]⟩, ⟨87, [⟨5,327⟩]⟩,
    ⟨95, [⟨2,324⟩]⟩, ⟨103, [⟨0,321⟩]⟩,
    ⟨109, [⟨0,318⟩]⟩, ⟨115, [⟨0,314⟩]⟩,
    ⟨121, [⟨0,311⟩]⟩, ⟨126, [⟨0,307⟩]⟩,
    ⟨130, [⟨0,304⟩]⟩, ⟨134, [⟨0,300⟩]⟩,
    ⟨138, [⟨0,296⟩]⟩, ⟨142, [⟨0,292⟩]⟩,
    ⟨145, [⟨0,288⟩]⟩, ⟨147, [⟨0,283⟩]⟩,
    ⟨150, [⟨0,279⟩]⟩, ⟨152, [⟨0,274⟩]⟩,
    ⟨154, [⟨0,270⟩]⟩, ⟨155, [⟨0,265⟩]⟩,
    ⟨156, [⟨0,260⟩]⟩,
    ⟨157, [⟨0,255⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_160 : Segment quarter 52 160 192 6750 :=
  Segment.checked 160 192 6750 [
    ⟨158, [⟨0,250⟩]⟩, ⟨158, [⟨0,244⟩]⟩,
    ⟨158, [⟨0,239⟩]⟩, ⟨157, [⟨0,233⟩]⟩,
    ⟨156, [⟨0,227⟩]⟩, ⟨154, [⟨0,221⟩]⟩,
    ⟨153, [⟨0,215⟩]⟩, ⟨150, [⟨0,208⟩]⟩,
    ⟨148, [⟨0,201⟩]⟩, ⟨145, [⟨0,194⟩]⟩,
    ⟨141, [⟨0,187⟩]⟩, ⟨137, [⟨0,179⟩]⟩,
    ⟨133, [⟨0,171⟩]⟩, ⟨128, [⟨0,163⟩]⟩,
    ⟨123, [⟨0,154⟩]⟩, ⟨117, [⟨0,145⟩]⟩,
    ⟨110, [⟨0,135⟩]⟩, ⟨102, [⟨0,124⟩]⟩,
    ⟨93, [⟨0,112⟩]⟩, ⟨83, [⟨0,99⟩]⟩,
    ⟨71, [⟨0,83⟩]⟩, ⟨56, [⟨0,64⟩]⟩,
    ⟨34, [⟨0,37⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_192 : Segment quarter 52 192 224 0 :=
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
theorem segment052_224 : Segment quarter 52 224 256 0 :=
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
theorem segment052_256 : Segment quarter 52 256 288 23 :=
  Segment.checked 256 288 23 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨23, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_288 : Segment quarter 52 288 320 4790 :=
  Segment.checked 288 320 4790 [
    ⟨37, [⟨0,31⟩]⟩, ⟨46, [⟨0,51⟩]⟩,
    ⟨53, [⟨0,63⟩]⟩, ⟨58, [⟨0,74⟩]⟩,
    ⟨62, [⟨0,83⟩]⟩, ⟨65, [⟨0,90⟩]⟩,
    ⟨67, [⟨0,98⟩]⟩, ⟨68, [⟨0,104⟩]⟩,
    ⟨68, [⟨0,110⟩]⟩, ⟨67, [⟨7,116⟩]⟩,
    ⟨65, [⟨10,121⟩]⟩, ⟨63, [⟨12,126⟩]⟩,
    ⟨59, [⟨13,131⟩]⟩, ⟨54, [⟨13,135⟩]⟩,
    ⟨48, [⟨14,139⟩]⟩, ⟨40, [⟨14,143⟩]⟩,
    ⟨29, [⟨14,147⟩]⟩, ⟨0, [⟨13,150⟩]⟩,
    ⟨0, [⟨13,153⟩]⟩, ⟨0, [⟨13,156⟩]⟩,
    ⟨0, [⟨13,159⟩]⟩, ⟨0, [⟨14,162⟩]⟩,
    ⟨0, [⟨14,164⟩]⟩, ⟨0, [⟨16,166⟩]⟩,
    ⟨0, [⟨18,168⟩]⟩, ⟨0, [⟨20,170⟩]⟩,
    ⟨0, [⟨22,171⟩]⟩, ⟨0, [⟨25,173⟩]⟩,
    ⟨0, [⟨28,174⟩]⟩, ⟨0, [⟨32,175⟩]⟩,
    ⟨0, [⟨36,176⟩]⟩,
    ⟨0, [⟨40,176⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_320 : Segment quarter 52 320 352 971 :=
  Segment.checked 320 352 971 [
    ⟨0, [⟨44,176⟩]⟩, ⟨0, [⟨49,176⟩]⟩,
    ⟨0, [⟨54,175⟩]⟩, ⟨0, [⟨59,174⟩]⟩,
    ⟨0, [⟨65,172⟩]⟩, ⟨0, [⟨72,170⟩]⟩,
    ⟨0, [⟨79,167⟩]⟩, ⟨0, [⟨87,164⟩]⟩,
    ⟨0, [⟨96,159⟩]⟩, ⟨0, [⟨108,151⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_352 : Segment quarter 52 352 384 0 :=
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
theorem segment052_384 : Segment quarter 52 384 416 10022 :=
  Segment.checked 384 416 10022 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,64⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨92, [⟨0,105⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨117, [⟨0,135⟩]⟩, ⟨128, [⟨0,148⟩]⟩,
    ⟨138, [⟨0,159⟩]⟩, ⟨147, [⟨0,170⟩]⟩,
    ⟨155, [⟨0,180⟩]⟩, ⟨163, [⟨0,190⟩]⟩,
    ⟨170, [⟨0,199⟩]⟩, ⟨177, [⟨0,208⟩]⟩,
    ⟨183, [⟨0,216⟩]⟩, ⟨189, [⟨0,224⟩]⟩,
    ⟨195, [⟨0,232⟩]⟩, ⟨201, [⟨0,240⟩]⟩,
    ⟨206, [⟨0,247⟩]⟩, ⟨210, [⟨0,254⟩]⟩,
    ⟨215, [⟨0,261⟩]⟩, ⟨219, [⟨0,268⟩]⟩,
    ⟨223, [⟨0,274⟩]⟩, ⟨227, [⟨0,281⟩]⟩,
    ⟨230, [⟨0,287⟩]⟩, ⟨233, [⟨0,293⟩]⟩,
    ⟨236, [⟨0,299⟩]⟩,
    ⟨239, [⟨0,305⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_416 : Segment quarter 52 416 448 19958 :=
  Segment.checked 416 448 19958 [
    ⟨241, [⟨0,311⟩]⟩, ⟨244, [⟨0,317⟩]⟩,
    ⟨246, [⟨0,322⟩]⟩, ⟨247, [⟨0,328⟩]⟩,
    ⟨249, [⟨0,333⟩]⟩, ⟨250, [⟨0,338⟩]⟩,
    ⟨251, [⟨0,343⟩]⟩, ⟨252, [⟨0,348⟩]⟩,
    ⟨252, [⟨0,353⟩]⟩, ⟨253, [⟨0,358⟩]⟩,
    ⟨253, [⟨0,363⟩]⟩, ⟨252, [⟨0,368⟩]⟩,
    ⟨252, [⟨0,372⟩]⟩, ⟨251, [⟨0,377⟩]⟩,
    ⟨250, [⟨0,381⟩]⟩, ⟨249, [⟨0,385⟩]⟩,
    ⟨248, [⟨0,390⟩]⟩, ⟨246, [⟨0,394⟩]⟩,
    ⟨244, [⟨0,398⟩]⟩, ⟨243, [⟨0,402⟩]⟩,
    ⟨240, [⟨0,406⟩]⟩, ⟨238, [⟨0,410⟩]⟩,
    ⟨236, [⟨0,414⟩]⟩, ⟨233, [⟨0,417⟩]⟩,
    ⟨230, [⟨0,421⟩]⟩, ⟨227, [⟨0,424⟩]⟩,
    ⟨224, [⟨0,428⟩]⟩, ⟨221, [⟨0,431⟩]⟩,
    ⟨217, [⟨0,434⟩]⟩, ⟨214, [⟨0,438⟩]⟩,
    ⟨210, [⟨0,441⟩]⟩,
    ⟨206, [⟨0,444⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_448 : Segment quarter 52 448 480 18676 :=
  Segment.checked 448 480 18676 [
    ⟨202, [⟨0,447⟩]⟩, ⟨197, [⟨0,450⟩]⟩,
    ⟨193, [⟨0,453⟩]⟩, ⟨188, [⟨0,455⟩]⟩,
    ⟨183, [⟨0,458⟩]⟩, ⟨178, [⟨0,461⟩]⟩,
    ⟨173, [⟨0,463⟩]⟩, ⟨168, [⟨0,466⟩]⟩,
    ⟨163, [⟨0,468⟩]⟩, ⟨157, [⟨0,470⟩]⟩,
    ⟨151, [⟨0,472⟩]⟩, ⟨146, [⟨0,475⟩]⟩,
    ⟨140, [⟨0,477⟩]⟩, ⟨134, [⟨0,479⟩]⟩,
    ⟨127, [⟨0,481⟩]⟩, ⟨121, [⟨0,482⟩]⟩,
    ⟨114, [⟨0,484⟩]⟩, ⟨108, [⟨0,486⟩]⟩,
    ⟨101, [⟨0,487⟩]⟩, ⟨94, [⟨0,489⟩]⟩,
    ⟨87, [⟨0,490⟩]⟩, ⟨79, [⟨7,492⟩]⟩,
    ⟨71, [⟨12,493⟩]⟩, ⟨63, [⟨14,494⟩]⟩,
    ⟨54, [⟨15,495⟩]⟩, ⟨45, [⟨16,496⟩]⟩,
    ⟨34, [⟨17,497⟩]⟩, ⟨20, [⟨17,498⟩]⟩,
    ⟨0, [⟨18,499⟩]⟩, ⟨0, [⟨18,500⟩]⟩,
    ⟨0, [⟨19,500⟩]⟩,
    ⟨0, [⟨20,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment052_480 : Segment quarter 52 480 512 17056 :=
  Segment.checked 480 512 17056 [
    ⟨0, [⟨21,501⟩]⟩, ⟨0, [⟨23,502⟩]⟩,
    ⟨0, [⟨25,502⟩]⟩, ⟨0, [⟨27,502⟩]⟩,
    ⟨0, [⟨30,502⟩]⟩, ⟨0, [⟨33,502⟩]⟩,
    ⟨0, [⟨37,502⟩]⟩, ⟨0, [⟨41,502⟩]⟩,
    ⟨0, [⟨45,502⟩]⟩, ⟨0, [⟨50,502⟩]⟩,
    ⟨0, [⟨55,501⟩]⟩, ⟨0, [⟨60,501⟩]⟩,
    ⟨23, [⟨65,500⟩]⟩, ⟨36, [⟨70,500⟩]⟩,
    ⟨47, [⟨0,24⟩, ⟨75,499⟩]⟩, ⟨56, [⟨0,35⟩, ⟨79,498⟩]⟩,
    ⟨65, [⟨0,44⟩, ⟨84,497⟩]⟩, ⟨73, [⟨0,51⟩, ⟨88,496⟩]⟩,
    ⟨81, [⟨0,58⟩, ⟨91,495⟩]⟩, ⟨89, [⟨0,65⟩, ⟨93,494⟩]⟩,
    ⟨96, [⟨0,73⟩, ⟨93,493⟩]⟩, ⟨104, [⟨0,81⟩, ⟨93,96⟩, ⟨96,492⟩]⟩,
    ⟨111, [⟨0,84⟩, ⟨84,96⟩, ⟨96,144⟩, ⟨144,491⟩]⟩, ⟨118, [⟨0,96⟩, ⟨96,120⟩, ⟨120,489⟩]⟩,
    ⟨125, [⟨0,96⟩, ⟨96,120⟩, ⟨120,488⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩,
    ⟨138, [⟨0,96⟩, ⟨96,144⟩, ⟨144,485⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,483⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,481⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,144⟩, ⟨144,480⟩]⟩,
    ⟨164, [⟨0,144⟩, ⟨144,478⟩]⟩,
    ⟨170, [⟨0,144⟩, ⟨144,476⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row052 : Segment quarter 52 0 512 147885 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment052_000 segment052_032) (Segment.join segment052_064 segment052_096)) (Segment.join (Segment.join segment052_128 segment052_160) (Segment.join segment052_192 segment052_224))) (Segment.join (Segment.join (Segment.join segment052_256 segment052_288) (Segment.join segment052_320 segment052_352)) (Segment.join (Segment.join segment052_384 segment052_416) (Segment.join segment052_448 segment052_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_000 : Segment quarter 53 0 32 21583 :=
  Segment.checked 0 32 21583 [
    ⟨178, [⟨0,144⟩, ⟨144,472⟩]⟩, ⟨184, [⟨0,96⟩, ⟨96,192⟩, ⟨192,470⟩]⟩,
    ⟨190, [⟨0,96⟩, ⟨96,192⟩, ⟨192,468⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨206, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨211, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,411⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,404⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨284, [⟨0,192⟩, ⟨192,386⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,382⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,378⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_032 : Segment quarter 53 32 64 18026 :=
  Segment.checked 32 64 18026 [
    ⟨287, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,366⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,362⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨281, [⟨0,312⟩, ⟨312,331⟩]⟩, ⟨280, [⟨0,312⟩, ⟨312,327⟩]⟩,
    ⟨278, [⟨0,312⟩, ⟨312,322⟩]⟩, ⟨276, [⟨0,288⟩, ⟨288,317⟩]⟩,
    ⟨274, [⟨0,288⟩, ⟨288,312⟩]⟩, ⟨271, [⟨0,308⟩]⟩,
    ⟨268, [⟨0,303⟩]⟩, ⟨266, [⟨0,298⟩]⟩,
    ⟨262, [⟨0,293⟩]⟩, ⟨259, [⟨0,288⟩]⟩,
    ⟨256, [⟨0,282⟩]⟩, ⟨252, [⟨0,277⟩]⟩,
    ⟨248, [⟨0,272⟩]⟩, ⟨244, [⟨0,266⟩]⟩,
    ⟨240, [⟨0,261⟩]⟩, ⟨235, [⟨0,255⟩]⟩,
    ⟨230, [⟨0,250⟩]⟩, ⟨225, [⟨0,244⟩]⟩,
    ⟨220, [⟨0,238⟩]⟩, ⟨215, [⟨0,232⟩]⟩,
    ⟨209, [⟨0,225⟩]⟩,
    ⟨203, [⟨0,219⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_064 : Segment quarter 53 64 96 7582 :=
  Segment.checked 64 96 7582 [
    ⟨197, [⟨0,213⟩]⟩, ⟨191, [⟨0,206⟩]⟩,
    ⟨184, [⟨0,199⟩]⟩, ⟨177, [⟨0,191⟩]⟩,
    ⟨170, [⟨0,184⟩]⟩, ⟨162, [⟨0,176⟩]⟩,
    ⟨154, [⟨0,168⟩]⟩, ⟨145, [⟨0,159⟩]⟩,
    ⟨136, [⟨0,150⟩]⟩, ⟨127, [⟨0,140⟩]⟩,
    ⟨117, [⟨0,129⟩]⟩, ⟨106, [⟨0,117⟩]⟩,
    ⟨94, [⟨0,104⟩, ⟨244,286⟩]⟩, ⟨80, [⟨0,89⟩, ⟨232,296⟩]⟩,
    ⟨63, [⟨0,71⟩, ⟨223,303⟩]⟩, ⟨42, [⟨0,46⟩, ⟨215,309⟩]⟩,
    ⟨0, [⟨208,315⟩]⟩, ⟨0, [⟨201,320⟩]⟩,
    ⟨0, [⟨194,324⟩]⟩, ⟨0, [⟨188,328⟩]⟩,
    ⟨0, [⟨182,332⟩]⟩, ⟨0, [⟨177,335⟩]⟩,
    ⟨0, [⟨171,338⟩]⟩, ⟨0, [⟨166,341⟩]⟩,
    ⟨0, [⟨161,344⟩]⟩, ⟨0, [⟨155,346⟩]⟩,
    ⟨0, [⟨150,349⟩]⟩, ⟨0, [⟨145,351⟩]⟩,
    ⟨0, [⟨141,353⟩]⟩, ⟨0, [⟨136,355⟩]⟩,
    ⟨0, [⟨131,357⟩]⟩,
    ⟨0, [⟨126,359⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_096 : Segment quarter 53 96 128 9802 :=
  Segment.checked 96 128 9802 [
    ⟨0, [⟨122,361⟩]⟩, ⟨0, [⟨117,362⟩]⟩,
    ⟨0, [⟨113,364⟩]⟩, ⟨0, [⟨108,365⟩]⟩,
    ⟨0, [⟨104,366⟩]⟩, ⟨0, [⟨100,367⟩]⟩,
    ⟨0, [⟨95,368⟩]⟩, ⟨0, [⟨91,369⟩]⟩,
    ⟨0, [⟨87,370⟩]⟩, ⟨0, [⟨83,371⟩]⟩,
    ⟨0, [⟨79,371⟩]⟩, ⟨0, [⟨75,372⟩]⟩,
    ⟨0, [⟨71,372⟩]⟩, ⟨0, [⟨67,372⟩]⟩,
    ⟨0, [⟨64,373⟩]⟩, ⟨0, [⟨60,373⟩]⟩,
    ⟨0, [⟨57,372⟩]⟩, ⟨0, [⟨53,372⟩]⟩,
    ⟨0, [⟨50,372⟩]⟩, ⟨0, [⟨46,372⟩]⟩,
    ⟨0, [⟨43,371⟩]⟩, ⟨0, [⟨40,370⟩]⟩,
    ⟨0, [⟨37,370⟩]⟩, ⟨0, [⟨34,369⟩]⟩,
    ⟨0, [⟨31,368⟩]⟩, ⟨0, [⟨28,367⟩]⟩,
    ⟨0, [⟨26,366⟩]⟩, ⟨0, [⟨23,365⟩]⟩,
    ⟨0, [⟨21,364⟩]⟩, ⟨0, [⟨19,362⟩]⟩,
    ⟨0, [⟨16,361⟩]⟩,
    ⟨0, [⟨14,359⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_128 : Segment quarter 53 128 160 12816 :=
  Segment.checked 128 160 12816 [
    ⟨0, [⟨13,358⟩]⟩, ⟨0, [⟨11,356⟩]⟩,
    ⟨0, [⟨10,354⟩]⟩, ⟨0, [⟨9,352⟩]⟩,
    ⟨0, [⟨8,350⟩]⟩, ⟨0, [⟨8,348⟩]⟩,
    ⟨0, [⟨8,346⟩]⟩, ⟨0, [⟨8,343⟩]⟩,
    ⟨32, [⟨8,341⟩]⟩, ⟨51, [⟨8,338⟩]⟩,
    ⟨64, [⟨7,335⟩]⟩, ⟨75, [⟨7,333⟩]⟩,
    ⟨85, [⟨6,330⟩]⟩, ⟨93, [⟨4,327⟩]⟩,
    ⟨100, [⟨0,324⟩]⟩, ⟨107, [⟨0,320⟩]⟩,
    ⟨113, [⟨0,317⟩]⟩, ⟨119, [⟨0,314⟩]⟩,
    ⟨124, [⟨0,310⟩]⟩, ⟨129, [⟨0,306⟩]⟩,
    ⟨133, [⟨0,303⟩]⟩, ⟨137, [⟨0,299⟩]⟩,
    ⟨141, [⟨0,295⟩]⟩, ⟨144, [⟨0,291⟩]⟩,
    ⟨147, [⟨0,287⟩]⟩, ⟨149, [⟨0,282⟩]⟩,
    ⟨152, [⟨0,278⟩]⟩, ⟨154, [⟨0,273⟩]⟩,
    ⟨155, [⟨0,268⟩]⟩, ⟨157, [⟨0,264⟩]⟩,
    ⟨158, [⟨0,259⟩]⟩,
    ⟨158, [⟨0,253⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_160 : Segment quarter 53 160 192 6605 :=
  Segment.checked 160 192 6605 [
    ⟨159, [⟨0,248⟩]⟩, ⟨159, [⟨0,243⟩]⟩,
    ⟨158, [⟨0,237⟩]⟩, ⟨157, [⟨0,231⟩]⟩,
    ⟨156, [⟨0,225⟩]⟩, ⟨154, [⟨0,219⟩]⟩,
    ⟨152, [⟨0,213⟩]⟩, ⟨150, [⟨0,206⟩]⟩,
    ⟨147, [⟨0,199⟩]⟩, ⟨144, [⟨0,192⟩]⟩,
    ⟨140, [⟨0,184⟩]⟩, ⟨136, [⟨0,177⟩]⟩,
    ⟨131, [⟨0,168⟩]⟩, ⟨126, [⟨0,160⟩]⟩,
    ⟨121, [⟨0,151⟩]⟩, ⟨114, [⟨0,141⟩]⟩,
    ⟨107, [⟨0,131⟩]⟩, ⟨99, [⟨0,119⟩]⟩,
    ⟨90, [⟨0,107⟩]⟩, ⟨79, [⟨0,93⟩]⟩,
    ⟨66, [⟨0,76⟩]⟩, ⟨49, [⟨0,55⟩]⟩,
    ⟨19, [⟨0,17⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_192 : Segment quarter 53 192 224 0 :=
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
theorem segment053_224 : Segment quarter 53 224 256 0 :=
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
theorem segment053_256 : Segment quarter 53 256 288 29 :=
  Segment.checked 256 288 29 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨29, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_288 : Segment quarter 53 288 320 4754 :=
  Segment.checked 288 320 4754 [
    ⟨41, [⟨0,40⟩]⟩, ⟨49, [⟨0,56⟩]⟩,
    ⟨55, [⟨0,67⟩]⟩, ⟨60, [⟨0,77⟩]⟩,
    ⟨63, [⟨0,85⟩]⟩, ⟨66, [⟨0,93⟩]⟩,
    ⟨67, [⟨0,100⟩]⟩, ⟨68, [⟨0,106⟩]⟩,
    ⟨67, [⟨5,112⟩]⟩, ⟨65, [⟨9,117⟩]⟩,
    ⟨63, [⟨11,122⟩]⟩, ⟨60, [⟨13,127⟩]⟩,
    ⟨55, [⟨13,132⟩]⟩, ⟨50, [⟨14,136⟩]⟩,
    ⟨43, [⟨14,140⟩]⟩, ⟨33, [⟨14,144⟩]⟩,
    ⟨16, [⟨14,147⟩]⟩, ⟨0, [⟨13,150⟩]⟩,
    ⟨0, [⟨13,153⟩]⟩, ⟨0, [⟨13,156⟩]⟩,
    ⟨0, [⟨13,159⟩]⟩, ⟨0, [⟨14,161⟩]⟩,
    ⟨0, [⟨15,163⟩]⟩, ⟨0, [⟨17,165⟩]⟩,
    ⟨0, [⟨19,167⟩]⟩, ⟨0, [⟨22,169⟩]⟩,
    ⟨0, [⟨24,170⟩]⟩, ⟨0, [⟨27,171⟩]⟩,
    ⟨0, [⟨31,172⟩]⟩, ⟨0, [⟨35,173⟩]⟩,
    ⟨0, [⟨39,174⟩]⟩,
    ⟨0, [⟨43,174⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_320 : Segment quarter 53 320 352 834 :=
  Segment.checked 320 352 834 [
    ⟨0, [⟨48,174⟩]⟩, ⟨0, [⟨53,173⟩]⟩,
    ⟨0, [⟨58,172⟩]⟩, ⟨0, [⟨64,170⟩]⟩,
    ⟨0, [⟨70,168⟩]⟩, ⟨0, [⟨77,165⟩]⟩,
    ⟨0, [⟨85,162⟩]⟩, ⟨0, [⟨94,157⟩]⟩,
    ⟨0, [⟨107,149⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_352 : Segment quarter 53 352 384 0 :=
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
theorem segment053_384 : Segment quarter 53 384 416 10239 :=
  Segment.checked 384 416 10239 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨65, [⟨0,74⟩]⟩, ⟨83, [⟨0,95⟩]⟩,
    ⟨97, [⟨0,112⟩]⟩, ⟨110, [⟨0,127⟩]⟩,
    ⟨121, [⟨0,140⟩]⟩, ⟨132, [⟨0,152⟩]⟩,
    ⟨141, [⟨0,164⟩]⟩, ⟨150, [⟨0,174⟩]⟩,
    ⟨158, [⟨0,184⟩]⟩, ⟨166, [⟨0,194⟩]⟩,
    ⟨173, [⟨0,203⟩]⟩, ⟨179, [⟨0,211⟩]⟩,
    ⟨186, [⟨0,219⟩]⟩, ⟨192, [⟨0,227⟩]⟩,
    ⟨197, [⟨0,235⟩]⟩, ⟨203, [⟨0,243⟩]⟩,
    ⟨207, [⟨0,250⟩]⟩, ⟨212, [⟨0,257⟩]⟩,
    ⟨216, [⟨0,264⟩]⟩, ⟨221, [⟨0,271⟩]⟩,
    ⟨224, [⟨0,277⟩]⟩, ⟨228, [⟨0,284⟩]⟩,
    ⟨231, [⟨0,290⟩]⟩, ⟨234, [⟨0,296⟩]⟩,
    ⟨237, [⟨0,302⟩]⟩,
    ⟨240, [⟨0,308⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_416 : Segment quarter 53 416 448 19978 :=
  Segment.checked 416 448 19978 [
    ⟨242, [⟨0,313⟩]⟩, ⟨244, [⟨0,319⟩]⟩,
    ⟨246, [⟨0,325⟩]⟩, ⟨248, [⟨0,330⟩]⟩,
    ⟨249, [⟨0,335⟩]⟩, ⟨250, [⟨0,340⟩]⟩,
    ⟨251, [⟨0,345⟩]⟩, ⟨252, [⟨0,350⟩]⟩,
    ⟨252, [⟨0,355⟩]⟩, ⟨252, [⟨0,360⟩]⟩,
    ⟨252, [⟨0,365⟩]⟩, ⟨252, [⟨0,370⟩]⟩,
    ⟨251, [⟨0,374⟩]⟩, ⟨250, [⟨0,379⟩]⟩,
    ⟨249, [⟨0,383⟩]⟩, ⟨248, [⟨0,387⟩]⟩,
    ⟨246, [⟨0,391⟩]⟩, ⟨245, [⟨0,396⟩]⟩,
    ⟨243, [⟨0,400⟩]⟩, ⟨241, [⟨0,404⟩]⟩,
    ⟨239, [⟨0,407⟩]⟩, ⟨237, [⟨0,411⟩]⟩,
    ⟨234, [⟨0,415⟩]⟩, ⟨231, [⟨0,419⟩]⟩,
    ⟨228, [⟨0,422⟩]⟩, ⟨225, [⟨0,426⟩]⟩,
    ⟨222, [⟨0,429⟩]⟩, ⟨219, [⟨0,432⟩]⟩,
    ⟨215, [⟨0,436⟩]⟩, ⟨211, [⟨0,439⟩]⟩,
    ⟨207, [⟨0,442⟩]⟩,
    ⟨203, [⟨0,445⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_448 : Segment quarter 53 448 480 18550 :=
  Segment.checked 448 480 18550 [
    ⟨199, [⟨0,448⟩]⟩, ⟨194, [⟨0,451⟩]⟩,
    ⟨190, [⟨0,454⟩]⟩, ⟨185, [⟨0,456⟩]⟩,
    ⟨180, [⟨0,459⟩]⟩, ⟨175, [⟨0,462⟩]⟩,
    ⟨170, [⟨0,464⟩]⟩, ⟨165, [⟨0,466⟩]⟩,
    ⟨159, [⟨0,469⟩]⟩, ⟨154, [⟨0,471⟩]⟩,
    ⟨148, [⟨0,473⟩]⟩, ⟨142, [⟨0,475⟩]⟩,
    ⟨136, [⟨0,477⟩]⟩, ⟨130, [⟨0,479⟩]⟩,
    ⟨124, [⟨0,481⟩]⟩, ⟨117, [⟨0,483⟩]⟩,
    ⟨110, [⟨0,485⟩]⟩, ⟨104, [⟨0,486⟩]⟩,
    ⟨97, [⟨0,488⟩]⟩, ⟨89, [⟨0,489⟩]⟩,
    ⟨82, [⟨4,491⟩]⟩, ⟨74, [⟨10,492⟩]⟩,
    ⟨66, [⟨13,493⟩]⟩, ⟨58, [⟨15,494⟩]⟩,
    ⟨49, [⟨16,495⟩]⟩, ⟨38, [⟨16,496⟩]⟩,
    ⟨26, [⟨17,497⟩]⟩, ⟨0, [⟨17,498⟩]⟩,
    ⟨0, [⟨18,499⟩]⟩, ⟨0, [⟨18,500⟩]⟩,
    ⟨0, [⟨19,500⟩]⟩,
    ⟨0, [⟨20,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment053_480 : Segment quarter 53 480 512 17123 :=
  Segment.checked 480 512 17123 [
    ⟨0, [⟨22,501⟩]⟩, ⟨0, [⟨24,501⟩]⟩,
    ⟨0, [⟨26,502⟩]⟩, ⟨0, [⟨29,502⟩]⟩,
    ⟨0, [⟨32,502⟩]⟩, ⟨0, [⟨35,502⟩]⟩,
    ⟨0, [⟨39,502⟩]⟩, ⟨0, [⟨43,502⟩]⟩,
    ⟨0, [⟨47,501⟩]⟩, ⟨0, [⟨52,501⟩]⟩,
    ⟨0, [⟨57,501⟩]⟩, ⟨10, [⟨62,500⟩]⟩,
    ⟨29, [⟨67,499⟩]⟩, ⟨41, [⟨0,16⟩, ⟨72,499⟩]⟩,
    ⟨51, [⟨0,30⟩, ⟨77,498⟩]⟩, ⟨60, [⟨0,40⟩, ⟨82,497⟩]⟩,
    ⟨69, [⟨0,48⟩, ⟨86,496⟩]⟩, ⟨77, [⟨0,55⟩, ⟨90,495⟩]⟩,
    ⟨85, [⟨0,62⟩, ⟨93,494⟩]⟩, ⟨93, [⟨0,69⟩, ⟨95,493⟩]⟩,
    ⟨100, [⟨0,77⟩, ⟨95,492⟩]⟩, ⟨107, [⟨0,86⟩, ⟨93,96⟩, ⟨96,144⟩, ⟨144,491⟩]⟩,
    ⟨114, [⟨0,48⟩, ⟨48,96⟩, ⟨96,120⟩, ⟨120,490⟩]⟩, ⟨121, [⟨0,96⟩, ⟨96,120⟩, ⟨120,488⟩]⟩,
    ⟨128, [⟨0,96⟩, ⟨96,120⟩, ⟨120,487⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,144⟩, ⟨144,485⟩]⟩,
    ⟨141, [⟨0,96⟩, ⟨96,144⟩, ⟨144,484⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,482⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,480⟩]⟩, ⟨160, [⟨0,96⟩, ⟨96,144⟩, ⟨144,478⟩]⟩,
    ⟨167, [⟨0,144⟩, ⟨144,476⟩]⟩,
    ⟨173, [⟨0,144⟩, ⟨144,474⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row053 : Segment quarter 53 0 512 147921 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment053_000 segment053_032) (Segment.join segment053_064 segment053_096)) (Segment.join (Segment.join segment053_128 segment053_160) (Segment.join segment053_192 segment053_224))) (Segment.join (Segment.join (Segment.join segment053_256 segment053_288) (Segment.join segment053_320 segment053_352)) (Segment.join (Segment.join segment053_384 segment053_416) (Segment.join segment053_448 segment053_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_000 : Segment quarter 54 0 32 21578 :=
  Segment.checked 0 32 21578 [
    ⟨181, [⟨0,144⟩, ⟨144,471⟩]⟩, ⟨187, [⟨0,96⟩, ⟨96,192⟩, ⟨192,469⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,413⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,402⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,398⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,380⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,376⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_032 : Segment quarter 54 32 64 17905 :=
  Segment.checked 32 64 17905 [
    ⟨287, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,346⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨282, [⟨0,312⟩, ⟨312,333⟩]⟩,
    ⟨281, [⟨0,312⟩, ⟨312,329⟩]⟩, ⟨279, [⟨0,312⟩, ⟨312,324⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,319⟩]⟩, ⟨275, [⟨0,288⟩, ⟨288,315⟩]⟩,
    ⟨273, [⟨0,309⟩, ⟨309,310⟩]⟩, ⟨270, [⟨0,305⟩]⟩,
    ⟨267, [⟨0,300⟩]⟩, ⟨264, [⟨0,295⟩]⟩,
    ⟨261, [⟨0,290⟩]⟩, ⟨258, [⟨0,285⟩]⟩,
    ⟨254, [⟨0,280⟩]⟩, ⟨250, [⟨0,274⟩]⟩,
    ⟨246, [⟨0,269⟩]⟩, ⟨242, [⟨0,264⟩]⟩,
    ⟨238, [⟨0,258⟩]⟩, ⟨233, [⟨0,252⟩]⟩,
    ⟨228, [⟨0,247⟩]⟩, ⟨223, [⟨0,241⟩]⟩,
    ⟨218, [⟨0,235⟩]⟩, ⟨212, [⟨0,229⟩]⟩,
    ⟨207, [⟨0,222⟩]⟩,
    ⟨201, [⟨0,216⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_064 : Segment quarter 54 64 96 7647 :=
  Segment.checked 64 96 7647 [
    ⟨194, [⟨0,209⟩]⟩, ⟨188, [⟨0,203⟩]⟩,
    ⟨181, [⟨0,196⟩]⟩, ⟨174, [⟨0,188⟩]⟩,
    ⟨166, [⟨0,180⟩]⟩, ⟨159, [⟨0,172⟩]⟩,
    ⟨150, [⟨0,164⟩]⟩, ⟨142, [⟨0,155⟩]⟩,
    ⟨133, [⟨0,146⟩]⟩, ⟨123, [⟨0,135⟩]⟩,
    ⟨112, [⟨0,124⟩]⟩, ⟨101, [⟨0,112⟩, ⟨245,286⟩]⟩,
    ⟨88, [⟨0,98⟩, ⟨233,296⟩]⟩, ⟨74, [⟨0,82⟩, ⟨224,304⟩]⟩,
    ⟨56, [⟨0,62⟩, ⟨216,310⟩]⟩, ⟨29, [⟨0,30⟩, ⟨209,315⟩]⟩,
    ⟨0, [⟨202,320⟩]⟩, ⟨0, [⟨196,325⟩]⟩,
    ⟨0, [⟨190,329⟩]⟩, ⟨0, [⟨184,332⟩]⟩,
    ⟨0, [⟨178,336⟩]⟩, ⟨0, [⟨173,339⟩]⟩,
    ⟨0, [⟨167,342⟩]⟩, ⟨0, [⟨162,345⟩]⟩,
    ⟨0, [⟨157,347⟩]⟩, ⟨0, [⟨152,350⟩]⟩,
    ⟨0, [⟨147,352⟩]⟩, ⟨0, [⟨142,354⟩]⟩,
    ⟨0, [⟨137,356⟩]⟩, ⟨0, [⟨132,358⟩]⟩,
    ⟨0, [⟨128,360⟩]⟩,
    ⟨0, [⟨123,362⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_096 : Segment quarter 54 96 128 9922 :=
  Segment.checked 96 128 9922 [
    ⟨0, [⟨118,363⟩]⟩, ⟨0, [⟨114,365⟩]⟩,
    ⟨0, [⟨109,366⟩]⟩, ⟨0, [⟨105,367⟩]⟩,
    ⟨0, [⟨101,368⟩]⟩, ⟨0, [⟨97,369⟩]⟩,
    ⟨0, [⟨92,370⟩]⟩, ⟨0, [⟨88,371⟩]⟩,
    ⟨0, [⟨84,372⟩]⟩, ⟨0, [⟨80,372⟩]⟩,
    ⟨0, [⟨76,373⟩]⟩, ⟨0, [⟨72,373⟩]⟩,
    ⟨0, [⟨69,374⟩]⟩, ⟨0, [⟨65,374⟩]⟩,
    ⟨0, [⟨61,374⟩]⟩, ⟨0, [⟨58,374⟩]⟩,
    ⟨0, [⟨54,374⟩]⟩, ⟨0, [⟨51,373⟩]⟩,
    ⟨0, [⟨47,373⟩]⟩, ⟨0, [⟨44,373⟩]⟩,
    ⟨0, [⟨41,372⟩]⟩, ⟨0, [⟨38,371⟩]⟩,
    ⟨0, [⟨35,371⟩]⟩, ⟨0, [⟨32,370⟩]⟩,
    ⟨0, [⟨29,369⟩]⟩, ⟨0, [⟨27,368⟩]⟩,
    ⟨0, [⟨24,367⟩]⟩, ⟨0, [⟨22,365⟩]⟩,
    ⟨0, [⟨19,364⟩]⟩, ⟨0, [⟨17,363⟩]⟩,
    ⟨0, [⟨15,361⟩]⟩,
    ⟨0, [⟨13,360⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_128 : Segment quarter 54 128 160 12919 :=
  Segment.checked 128 160 12919 [
    ⟨0, [⟨12,358⟩]⟩, ⟨0, [⟨10,356⟩]⟩,
    ⟨0, [⟨9,354⟩]⟩, ⟨0, [⟨9,352⟩]⟩,
    ⟨0, [⟨8,350⟩]⟩, ⟨0, [⟨8,348⟩]⟩,
    ⟨0, [⟨8,346⟩]⟩, ⟨22, [⟨8,343⟩]⟩,
    ⟨45, [⟨8,341⟩]⟩, ⟨60, [⟨8,338⟩]⟩,
    ⟨72, [⟨7,335⟩]⟩, ⟨82, [⟨6,332⟩]⟩,
    ⟨90, [⟨5,329⟩]⟩, ⟨98, [⟨0,326⟩]⟩,
    ⟨105, [⟨0,323⟩]⟩, ⟨112, [⟨0,320⟩]⟩,
    ⟨117, [⟨0,316⟩]⟩, ⟨123, [⟨0,313⟩]⟩,
    ⟨128, [⟨0,309⟩]⟩, ⟨132, [⟨0,306⟩]⟩,
    ⟨136, [⟨0,302⟩]⟩, ⟨140, [⟨0,298⟩]⟩,
    ⟨143, [⟨0,294⟩]⟩, ⟨146, [⟨0,290⟩]⟩,
    ⟨149, [⟨0,285⟩]⟩, ⟨151, [⟨0,281⟩]⟩,
    ⟨154, [⟨0,277⟩]⟩, ⟨155, [⟨0,272⟩]⟩,
    ⟨157, [⟨0,267⟩]⟩, ⟨158, [⟨0,262⟩]⟩,
    ⟨159, [⟨0,257⟩]⟩,
    ⟨159, [⟨0,252⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_160 : Segment quarter 54 160 192 6448 :=
  Segment.checked 160 192 6448 [
    ⟨159, [⟨0,246⟩]⟩, ⟨159, [⟨0,241⟩]⟩,
    ⟨158, [⟨0,235⟩]⟩, ⟨157, [⟨0,229⟩]⟩,
    ⟨156, [⟨0,223⟩]⟩, ⟨154, [⟨0,217⟩]⟩,
    ⟨152, [⟨0,210⟩]⟩, ⟨149, [⟨0,204⟩]⟩,
    ⟨146, [⟨0,197⟩]⟩, ⟨143, [⟨0,189⟩]⟩,
    ⟨139, [⟨0,182⟩]⟩, ⟨135, [⟨0,174⟩]⟩,
    ⟨130, [⟨0,165⟩]⟩, ⟨124, [⟨0,157⟩]⟩,
    ⟨118, [⟨0,147⟩]⟩, ⟨112, [⟨0,137⟩]⟩,
    ⟨104, [⟨0,127⟩]⟩, ⟨96, [⟨0,115⟩]⟩,
    ⟨86, [⟨0,102⟩]⟩, ⟨74, [⟨0,87⟩]⟩,
    ⟨60, [⟨0,69⟩]⟩, ⟨40, [⟨0,44⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_192 : Segment quarter 54 192 224 0 :=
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
theorem segment054_224 : Segment quarter 54 224 256 0 :=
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
theorem segment054_256 : Segment quarter 54 256 288 74 :=
  Segment.checked 256 288 74 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨18, []⟩,
    ⟨34, [⟨0,22⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_288 : Segment quarter 54 288 320 4683 :=
  Segment.checked 288 320 4683 [
    ⟨44, [⟨0,46⟩]⟩, ⟨51, [⟨0,60⟩]⟩,
    ⟨56, [⟨0,71⟩]⟩, ⟨61, [⟨0,80⟩]⟩,
    ⟨64, [⟨0,88⟩]⟩, ⟨66, [⟨0,95⟩]⟩,
    ⟨67, [⟨0,101⟩]⟩, ⟨66, [⟨4,107⟩]⟩,
    ⟨65, [⟨9,113⟩]⟩, ⟨63, [⟨11,118⟩]⟩,
    ⟨60, [⟨13,123⟩]⟩, ⟨57, [⟨13,128⟩]⟩,
    ⟨52, [⟨14,132⟩]⟩, ⟨45, [⟨14,136⟩]⟩,
    ⟨36, [⟨14,140⟩]⟩, ⟨23, [⟨14,144⟩]⟩,
    ⟨0, [⟨14,147⟩]⟩, ⟨0, [⟨13,150⟩]⟩,
    ⟨0, [⟨13,153⟩]⟩, ⟨0, [⟨13,156⟩]⟩,
    ⟨0, [⟨14,158⟩]⟩, ⟨0, [⟨15,161⟩]⟩,
    ⟨0, [⟨17,163⟩]⟩, ⟨0, [⟨19,165⟩]⟩,
    ⟨0, [⟨21,166⟩]⟩, ⟨0, [⟨24,168⟩]⟩,
    ⟨0, [⟨27,169⟩]⟩, ⟨0, [⟨30,170⟩]⟩,
    ⟨0, [⟨34,171⟩]⟩, ⟨0, [⟨38,171⟩]⟩,
    ⟨0, [⟨42,172⟩]⟩,
    ⟨0, [⟨46,171⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_320 : Segment quarter 54 320 352 703 :=
  Segment.checked 320 352 703 [
    ⟨0, [⟨51,171⟩]⟩, ⟨0, [⟨57,170⟩]⟩,
    ⟨0, [⟨63,168⟩]⟩, ⟨0, [⟨69,166⟩]⟩,
    ⟨0, [⟨76,164⟩]⟩, ⟨0, [⟨84,160⟩]⟩,
    ⟨0, [⟨93,155⟩]⟩, ⟨0, [⟨105,147⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_352 : Segment quarter 54 352 384 0 :=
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
theorem segment054_384 : Segment quarter 54 384 416 10432 :=
  Segment.checked 384 416 10432 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨103, [⟨0,118⟩]⟩, ⟨115, [⟨0,132⟩]⟩,
    ⟨126, [⟨0,145⟩]⟩, ⟨136, [⟨0,157⟩]⟩,
    ⟨145, [⟨0,168⟩]⟩, ⟨153, [⟨0,178⟩]⟩,
    ⟨161, [⟨0,188⟩]⟩, ⟨168, [⟨0,197⟩]⟩,
    ⟨175, [⟨0,206⟩]⟩, ⟨182, [⟨0,215⟩]⟩,
    ⟨188, [⟨0,223⟩]⟩, ⟨194, [⟨0,231⟩]⟩,
    ⟨199, [⟨0,238⟩]⟩, ⟨204, [⟨0,246⟩]⟩,
    ⟨209, [⟨0,253⟩]⟩, ⟨214, [⟨0,260⟩]⟩,
    ⟨218, [⟨0,267⟩]⟩, ⟨222, [⟨0,273⟩]⟩,
    ⟨226, [⟨0,280⟩]⟩, ⟨229, [⟨0,286⟩]⟩,
    ⟨232, [⟨0,292⟩]⟩, ⟨235, [⟨0,298⟩]⟩,
    ⟨238, [⟨0,304⟩]⟩,
    ⟨240, [⟨0,310⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_416 : Segment quarter 54 416 448 19997 :=
  Segment.checked 416 448 19997 [
    ⟨243, [⟨0,316⟩]⟩, ⟨245, [⟨0,321⟩]⟩,
    ⟨246, [⟨0,327⟩]⟩, ⟨248, [⟨0,332⟩]⟩,
    ⟨249, [⟨0,337⟩]⟩, ⟨250, [⟨0,342⟩]⟩,
    ⟨251, [⟨0,348⟩]⟩, ⟨251, [⟨0,352⟩]⟩,
    ⟨252, [⟨0,357⟩]⟩, ⟨252, [⟨0,362⟩]⟩,
    ⟨251, [⟨0,367⟩]⟩, ⟨251, [⟨0,371⟩]⟩,
    ⟨250, [⟨0,376⟩]⟩, ⟨249, [⟨0,380⟩]⟩,
    ⟨248, [⟨0,385⟩]⟩, ⟨247, [⟨0,389⟩]⟩,
    ⟨245, [⟨0,393⟩]⟩, ⟨244, [⟨0,397⟩]⟩,
    ⟨242, [⟨0,401⟩]⟩, ⟨240, [⟨0,405⟩]⟩,
    ⟨237, [⟨0,409⟩]⟩, ⟨235, [⟨0,413⟩]⟩,
    ⟨232, [⟨0,416⟩]⟩, ⟨229, [⟨0,420⟩]⟩,
    ⟨226, [⟨0,424⟩]⟩, ⟨223, [⟨0,427⟩]⟩,
    ⟨220, [⟨0,430⟩]⟩, ⟨216, [⟨0,434⟩]⟩,
    ⟨213, [⟨0,437⟩]⟩, ⟨209, [⟨0,440⟩]⟩,
    ⟨205, [⟨0,443⟩]⟩,
    ⟨201, [⟨0,446⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_448 : Segment quarter 54 448 480 18441 :=
  Segment.checked 448 480 18441 [
    ⟨196, [⟨0,449⟩]⟩, ⟨192, [⟨0,452⟩]⟩,
    ⟨187, [⟨0,455⟩]⟩, ⟨182, [⟨0,457⟩]⟩,
    ⟨177, [⟨0,460⟩]⟩, ⟨172, [⟨0,462⟩]⟩,
    ⟨167, [⟨0,465⟩]⟩, ⟨162, [⟨0,467⟩]⟩,
    ⟨156, [⟨0,470⟩]⟩, ⟨150, [⟨0,472⟩]⟩,
    ⟨145, [⟨0,474⟩]⟩, ⟨139, [⟨0,476⟩]⟩,
    ⟨132, [⟨0,478⟩]⟩, ⟨126, [⟨0,480⟩]⟩,
    ⟨120, [⟨0,482⟩]⟩, ⟨113, [⟨0,483⟩]⟩,
    ⟨106, [⟨0,485⟩]⟩, ⟨99, [⟨0,487⟩]⟩,
    ⟨92, [⟨0,488⟩]⟩, ⟨85, [⟨0,490⟩]⟩,
    ⟨77, [⟨9,491⟩]⟩, ⟨69, [⟨12,492⟩]⟩,
    ⟨61, [⟨14,493⟩]⟩, ⟨52, [⟨15,495⟩]⟩,
    ⟨42, [⟨16,496⟩]⟩, ⟨31, [⟨16,497⟩]⟩,
    ⟨14, [⟨17,497⟩]⟩, ⟨0, [⟨17,498⟩]⟩,
    ⟨0, [⟨18,499⟩]⟩, ⟨0, [⟨19,500⟩]⟩,
    ⟨0, [⟨20,500⟩]⟩,
    ⟨0, [⟨21,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment054_480 : Segment quarter 54 480 512 17181 :=
  Segment.checked 480 512 17181 [
    ⟨0, [⟨23,501⟩]⟩, ⟨0, [⟨25,501⟩]⟩,
    ⟨0, [⟨27,501⟩]⟩, ⟨0, [⟨30,502⟩]⟩,
    ⟨0, [⟨33,502⟩]⟩, ⟨0, [⟨37,502⟩]⟩,
    ⟨0, [⟨41,501⟩]⟩, ⟨0, [⟨45,501⟩]⟩,
    ⟨0, [⟨50,501⟩]⟩, ⟨0, [⟨54,500⟩]⟩,
    ⟨0, [⟨59,500⟩]⟩, ⟨20, [⟨65,499⟩]⟩,
    ⟨34, [⟨70,499⟩]⟩, ⟨45, [⟨0,24⟩, ⟨75,498⟩]⟩,
    ⟨55, [⟨0,35⟩, ⟨80,497⟩]⟩, ⟨64, [⟨0,44⟩, ⟨84,496⟩]⟩,
    ⟨73, [⟨0,51⟩, ⟨88,496⟩]⟩, ⟨81, [⟨0,59⟩, ⟨92,495⟩]⟩,
    ⟨88, [⟨0,65⟩, ⟨95,493⟩]⟩, ⟨96, [⟨0,73⟩, ⟨96,492⟩]⟩,
    ⟨103, [⟨0,81⟩, ⟨96,491⟩]⟩, ⟨111, [⟨0,90⟩, ⟨90,96⟩, ⟨96,120⟩, ⟨120,490⟩]⟩,
    ⟨118, [⟨0,96⟩, ⟨96,120⟩, ⟨120,488⟩]⟩, ⟨125, [⟨0,96⟩, ⟨96,120⟩, ⟨120,487⟩]⟩,
    ⟨131, [⟨0,96⟩, ⟨96,120⟩, ⟨120,486⟩]⟩, ⟨138, [⟨0,96⟩, ⟨96,144⟩, ⟨144,484⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,482⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,481⟩]⟩,
    ⟨157, [⟨0,96⟩, ⟨96,144⟩, ⟨144,479⟩]⟩, ⟨164, [⟨0,144⟩, ⟨144,477⟩]⟩,
    ⟨170, [⟨0,144⟩, ⟨144,475⟩]⟩,
    ⟨175, [⟨0,144⟩, ⟨144,473⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row054 : Segment quarter 54 0 512 147930 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment054_000 segment054_032) (Segment.join segment054_064 segment054_096)) (Segment.join (Segment.join segment054_128 segment054_160) (Segment.join segment054_192 segment054_224))) (Segment.join (Segment.join (Segment.join segment054_256 segment054_288) (Segment.join segment054_320 segment054_352)) (Segment.join (Segment.join segment054_384 segment054_416) (Segment.join segment054_448 segment054_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_000 : Segment quarter 55 0 32 21574 :=
  Segment.checked 0 32 21574 [
    ⟨184, [⟨0,144⟩, ⟨144,470⟩]⟩, ⟨190, [⟨0,96⟩, ⟨96,192⟩, ⟨192,467⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨201, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,404⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,400⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,396⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,377⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,373⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_032 : Segment quarter 55 32 64 17785 :=
  Segment.checked 32 64 17785 [
    ⟨288, [⟨0,288⟩, ⟨288,369⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,365⟩]⟩,
    ⟨288, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨288, [⟨0,288⟩, ⟨288,357⟩]⟩,
    ⟨287, [⟨0,288⟩, ⟨288,353⟩]⟩, ⟨287, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨283, [⟨0,312⟩, ⟨312,335⟩]⟩, ⟨282, [⟨0,312⟩, ⟨312,331⟩]⟩,
    ⟨280, [⟨0,312⟩, ⟨312,326⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,322⟩]⟩,
    ⟨276, [⟨0,288⟩, ⟨288,317⟩]⟩, ⟨274, [⟨0,288⟩, ⟨288,312⟩]⟩,
    ⟨272, [⟨0,307⟩]⟩, ⟨269, [⟨0,302⟩]⟩,
    ⟨266, [⟨0,297⟩]⟩, ⟨263, [⟨0,292⟩]⟩,
    ⟨260, [⟨0,287⟩]⟩, ⟨256, [⟨0,282⟩]⟩,
    ⟨253, [⟨0,277⟩]⟩, ⟨249, [⟨0,272⟩]⟩,
    ⟨245, [⟨0,266⟩]⟩, ⟨240, [⟨0,261⟩]⟩,
    ⟨236, [⟨0,255⟩]⟩, ⟨231, [⟨0,250⟩]⟩,
    ⟨226, [⟨0,244⟩]⟩, ⟨221, [⟨0,238⟩]⟩,
    ⟨216, [⟨0,232⟩]⟩, ⟨210, [⟨0,226⟩]⟩,
    ⟨204, [⟨0,219⟩]⟩,
    ⟨198, [⟨0,213⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_064 : Segment quarter 55 64 96 7692 :=
  Segment.checked 64 96 7692 [
    ⟨192, [⟨0,206⟩]⟩, ⟨185, [⟨0,199⟩]⟩,
    ⟨178, [⟨0,192⟩]⟩, ⟨171, [⟨0,185⟩]⟩,
    ⟨163, [⟨0,177⟩]⟩, ⟨155, [⟨0,169⟩]⟩,
    ⟨147, [⟨0,160⟩]⟩, ⟨138, [⟨0,151⟩]⟩,
    ⟨129, [⟨0,141⟩]⟩, ⟨118, [⟨0,131⟩]⟩,
    ⟨108, [⟨0,119⟩, ⟨246,287⟩]⟩, ⟨96, [⟨0,107⟩, ⟨234,297⟩]⟩,
    ⟨82, [⟨0,92⟩, ⟨225,305⟩]⟩, ⟨67, [⟨0,75⟩, ⟨217,311⟩]⟩,
    ⟨47, [⟨0,52⟩, ⟨210,316⟩]⟩, ⟨0, [⟨203,321⟩]⟩,
    ⟨0, [⟨197,325⟩]⟩, ⟨0, [⟨191,329⟩]⟩,
    ⟨0, [⟨185,333⟩]⟩, ⟨0, [⟨179,336⟩]⟩,
    ⟨0, [⟨174,340⟩]⟩, ⟨0, [⟨168,343⟩]⟩,
    ⟨0, [⟨163,345⟩]⟩, ⟨0, [⟨158,348⟩]⟩,
    ⟨0, [⟨153,351⟩]⟩, ⟨0, [⟨148,353⟩]⟩,
    ⟨0, [⟨143,355⟩]⟩, ⟨0, [⟨138,357⟩]⟩,
    ⟨0, [⟨134,359⟩]⟩, ⟨0, [⟨129,361⟩]⟩,
    ⟨0, [⟨124,363⟩]⟩,
    ⟨0, [⟨120,364⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_096 : Segment quarter 55 96 128 10039 :=
  Segment.checked 96 128 10039 [
    ⟨0, [⟨115,366⟩]⟩, ⟨0, [⟨111,367⟩]⟩,
    ⟨0, [⟨106,368⟩]⟩, ⟨0, [⟨102,370⟩]⟩,
    ⟨0, [⟨98,371⟩]⟩, ⟨0, [⟨94,372⟩]⟩,
    ⟨0, [⟨90,372⟩]⟩, ⟨0, [⟨85,373⟩]⟩,
    ⟨0, [⟨81,374⟩]⟩, ⟨0, [⟨78,374⟩]⟩,
    ⟨0, [⟨74,375⟩]⟩, ⟨0, [⟨70,375⟩]⟩,
    ⟨0, [⟨66,375⟩]⟩, ⟨0, [⟨62,375⟩]⟩,
    ⟨0, [⟨59,375⟩]⟩, ⟨0, [⟨55,375⟩]⟩,
    ⟨0, [⟨52,375⟩]⟩, ⟨0, [⟨49,375⟩]⟩,
    ⟨0, [⟨45,374⟩]⟩, ⟨0, [⟨42,374⟩]⟩,
    ⟨0, [⟨39,373⟩]⟩, ⟨0, [⟨36,372⟩]⟩,
    ⟨0, [⟨33,372⟩]⟩, ⟨0, [⟨30,371⟩]⟩,
    ⟨0, [⟨27,370⟩]⟩, ⟨0, [⟨25,369⟩]⟩,
    ⟨0, [⟨22,367⟩]⟩, ⟨0, [⟨20,366⟩]⟩,
    ⟨0, [⟨18,365⟩]⟩, ⟨0, [⟨16,363⟩]⟩,
    ⟨0, [⟨14,362⟩]⟩,
    ⟨0, [⟨12,360⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_128 : Segment quarter 55 128 160 13011 :=
  Segment.checked 128 160 13011 [
    ⟨0, [⟨11,358⟩]⟩, ⟨0, [⟨10,356⟩]⟩,
    ⟨0, [⟨9,354⟩]⟩, ⟨0, [⟨8,352⟩]⟩,
    ⟨0, [⟨8,350⟩]⟩, ⟨0, [⟨8,348⟩]⟩,
    ⟨0, [⟨8,345⟩]⟩, ⟨39, [⟨8,343⟩]⟩,
    ⟨56, [⟨8,340⟩]⟩, ⟨68, [⟨7,338⟩]⟩,
    ⟨79, [⟨7,335⟩]⟩, ⟨88, [⟨5,332⟩]⟩,
    ⟨96, [⟨2,329⟩]⟩, ⟨103, [⟨0,326⟩]⟩,
    ⟨110, [⟨0,323⟩]⟩, ⟨116, [⟨0,319⟩]⟩,
    ⟨121, [⟨0,316⟩]⟩, ⟨126, [⟨0,312⟩]⟩,
    ⟨131, [⟨0,309⟩]⟩, ⟨135, [⟨0,305⟩]⟩,
    ⟨139, [⟨0,301⟩]⟩, ⟨143, [⟨0,297⟩]⟩,
    ⟨146, [⟨0,293⟩]⟩, ⟨149, [⟨0,289⟩]⟩,
    ⟨151, [⟨0,284⟩]⟩, ⟨153, [⟨0,280⟩]⟩,
    ⟨155, [⟨0,275⟩]⟩, ⟨157, [⟨0,271⟩]⟩,
    ⟨158, [⟨0,266⟩]⟩, ⟨159, [⟨0,261⟩]⟩,
    ⟨160, [⟨0,255⟩]⟩,
    ⟨160, [⟨0,250⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_160 : Segment quarter 55 160 192 6313 :=
  Segment.checked 160 192 6313 [
    ⟨160, [⟨0,245⟩]⟩, ⟨160, [⟨0,239⟩]⟩,
    ⟨159, [⟨0,233⟩]⟩, ⟨157, [⟨0,227⟩]⟩,
    ⟨156, [⟨0,221⟩]⟩, ⟨154, [⟨0,215⟩]⟩,
    ⟨151, [⟨0,208⟩]⟩, ⟨149, [⟨0,201⟩]⟩,
    ⟨145, [⟨0,194⟩]⟩, ⟨142, [⟨0,187⟩]⟩,
    ⟨138, [⟨0,179⟩]⟩, ⟨133, [⟨0,171⟩]⟩,
    ⟨128, [⟨0,162⟩]⟩, ⟨122, [⟨0,153⟩]⟩,
    ⟨116, [⟨0,144⟩]⟩, ⟨109, [⟨0,133⟩]⟩,
    ⟨101, [⟨0,122⟩]⟩, ⟨92, [⟨0,110⟩]⟩,
    ⟨82, [⟨0,96⟩]⟩, ⟨69, [⟨0,80⟩]⟩,
    ⟨53, [⟨0,60⟩]⟩, ⟨28, [⟨0,29⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_192 : Segment quarter 55 192 224 0 :=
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
theorem segment055_224 : Segment quarter 55 224 256 0 :=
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
theorem segment055_256 : Segment quarter 55 256 288 97 :=
  Segment.checked 256 288 97 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨26, []⟩,
    ⟨38, [⟨0,33⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_288 : Segment quarter 55 288 320 4613 :=
  Segment.checked 288 320 4613 [
    ⟨47, [⟨0,52⟩]⟩, ⟨53, [⟨0,64⟩]⟩,
    ⟨58, [⟨0,74⟩]⟩, ⟨61, [⟨0,82⟩]⟩,
    ⟨64, [⟨0,90⟩]⟩, ⟨65, [⟨0,97⟩]⟩,
    ⟨66, [⟨0,103⟩]⟩, ⟨65, [⟨8,109⟩]⟩,
    ⟨63, [⟨11,114⟩]⟩, ⟨61, [⟨12,120⟩]⟩,
    ⟨57, [⟨13,124⟩]⟩, ⟨53, [⟨14,129⟩]⟩,
    ⟨47, [⟨14,133⟩]⟩, ⟨39, [⟨14,137⟩]⟩,
    ⟨28, [⟨14,141⟩]⟩, ⟨0, [⟨14,144⟩]⟩,
    ⟨0, [⟨14,147⟩]⟩, ⟨0, [⟨13,150⟩]⟩,
    ⟨0, [⟨13,153⟩]⟩, ⟨0, [⟨14,156⟩]⟩,
    ⟨0, [⟨15,158⟩]⟩, ⟨0, [⟨16,160⟩]⟩,
    ⟨0, [⟨18,162⟩]⟩, ⟨0, [⟨20,164⟩]⟩,
    ⟨0, [⟨23,165⟩]⟩, ⟨0, [⟨26,167⟩]⟩,
    ⟨0, [⟨29,168⟩]⟩, ⟨0, [⟨33,168⟩]⟩,
    ⟨0, [⟨37,169⟩]⟩, ⟨0, [⟨41,169⟩]⟩,
    ⟨0, [⟨45,169⟩]⟩,
    ⟨0, [⟨50,169⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_320 : Segment quarter 55 320 352 578 :=
  Segment.checked 320 352 578 [
    ⟨0, [⟨56,168⟩]⟩, ⟨0, [⟨61,166⟩]⟩,
    ⟨0, [⟨68,164⟩]⟩, ⟨0, [⟨75,162⟩]⟩,
    ⟨0, [⟨82,158⟩]⟩, ⟨0, [⟨92,153⟩]⟩,
    ⟨0, [⟨104,145⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_352 : Segment quarter 55 352 384 0 :=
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
theorem segment055_384 : Segment quarter 55 384 416 10682 :=
  Segment.checked 384 416 10682 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨32, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨95, [⟨0,109⟩]⟩,
    ⟨108, [⟨0,124⟩]⟩, ⟨119, [⟨0,138⟩]⟩,
    ⟨130, [⟨0,150⟩]⟩, ⟨139, [⟨0,161⟩]⟩,
    ⟨148, [⟨0,172⟩]⟩, ⟨156, [⟨0,182⟩]⟩,
    ⟨164, [⟨0,192⟩]⟩, ⟨171, [⟨0,201⟩]⟩,
    ⟨178, [⟨0,210⟩]⟩, ⟨184, [⟨0,218⟩]⟩,
    ⟨190, [⟨0,226⟩]⟩, ⟨196, [⟨0,234⟩]⟩,
    ⟨201, [⟨0,241⟩]⟩, ⟨206, [⟨0,249⟩]⟩,
    ⟨211, [⟨0,256⟩]⟩, ⟨215, [⟨0,263⟩]⟩,
    ⟨219, [⟨0,269⟩]⟩, ⟨223, [⟨0,276⟩]⟩,
    ⟨227, [⟨0,282⟩]⟩, ⟨230, [⟨0,289⟩]⟩,
    ⟨233, [⟨0,295⟩]⟩, ⟨236, [⟨0,301⟩]⟩,
    ⟨239, [⟨0,307⟩]⟩,
    ⟨241, [⟨0,312⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_416 : Segment quarter 55 416 448 20013 :=
  Segment.checked 416 448 20013 [
    ⟨243, [⟨0,318⟩]⟩, ⟨245, [⟨0,324⟩]⟩,
    ⟨247, [⟨0,329⟩]⟩, ⟨248, [⟨0,334⟩]⟩,
    ⟨249, [⟨0,339⟩]⟩, ⟨250, [⟨0,345⟩]⟩,
    ⟨251, [⟨0,350⟩]⟩, ⟨251, [⟨0,354⟩]⟩,
    ⟨251, [⟨0,359⟩]⟩, ⟨251, [⟨0,364⟩]⟩,
    ⟨251, [⟨0,369⟩]⟩, ⟨250, [⟨0,373⟩]⟩,
    ⟨249, [⟨0,378⟩]⟩, ⟨248, [⟨0,382⟩]⟩,
    ⟨247, [⟨0,386⟩]⟩, ⟨246, [⟨0,391⟩]⟩,
    ⟨244, [⟨0,395⟩]⟩, ⟨242, [⟨0,399⟩]⟩,
    ⟨240, [⟨0,403⟩]⟩, ⟨238, [⟨0,407⟩]⟩,
    ⟨236, [⟨0,411⟩]⟩, ⟨233, [⟨0,414⟩]⟩,
    ⟨230, [⟨0,418⟩]⟩, ⟨227, [⟨0,421⟩]⟩,
    ⟨224, [⟨0,425⟩]⟩, ⟨221, [⟨0,428⟩]⟩,
    ⟨218, [⟨0,432⟩]⟩, ⟨214, [⟨0,435⟩]⟩,
    ⟨210, [⟨0,438⟩]⟩, ⟨206, [⟨0,441⟩]⟩,
    ⟨202, [⟨0,444⟩]⟩,
    ⟨198, [⟨0,447⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_448 : Segment quarter 55 448 480 18325 :=
  Segment.checked 448 480 18325 [
    ⟨194, [⟨0,450⟩]⟩, ⟨189, [⟨0,453⟩]⟩,
    ⟨184, [⟨0,456⟩]⟩, ⟨179, [⟨0,458⟩]⟩,
    ⟨174, [⟨0,461⟩]⟩, ⟨169, [⟨0,463⟩]⟩,
    ⟨164, [⟨0,466⟩]⟩, ⟨158, [⟨0,468⟩]⟩,
    ⟨153, [⟨0,470⟩]⟩, ⟨147, [⟨0,473⟩]⟩,
    ⟨141, [⟨0,475⟩]⟩, ⟨135, [⟨0,477⟩]⟩,
    ⟨129, [⟨0,479⟩]⟩, ⟨122, [⟨0,480⟩]⟩,
    ⟨116, [⟨0,482⟩]⟩, ⟨109, [⟨0,484⟩]⟩,
    ⟨102, [⟨0,486⟩]⟩, ⟨95, [⟨0,487⟩]⟩,
    ⟨88, [⟨0,489⟩]⟩, ⟨80, [⟨6,490⟩]⟩,
    ⟨73, [⟨11,491⟩]⟩, ⟨64, [⟨13,493⟩]⟩,
    ⟨56, [⟨15,494⟩]⟩, ⟨46, [⟨16,495⟩]⟩,
    ⟨35, [⟨16,496⟩]⟩, ⟨21, [⟨16,497⟩]⟩,
    ⟨0, [⟨17,498⟩]⟩, ⟨0, [⟨17,498⟩]⟩,
    ⟨0, [⟨18,499⟩]⟩, ⟨0, [⟨19,500⟩]⟩,
    ⟨0, [⟨20,500⟩]⟩,
    ⟨0, [⟨22,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment055_480 : Segment quarter 55 480 512 17242 :=
  Segment.checked 480 512 17242 [
    ⟨0, [⟨24,501⟩]⟩, ⟨0, [⟨26,501⟩]⟩,
    ⟨0, [⟨29,501⟩]⟩, ⟨0, [⟨32,501⟩]⟩,
    ⟨0, [⟨35,501⟩]⟩, ⟨0, [⟨39,501⟩]⟩,
    ⟨0, [⟨43,501⟩]⟩, ⟨0, [⟨47,501⟩]⟩,
    ⟨0, [⟨52,500⟩]⟩, ⟨0, [⟨57,500⟩]⟩,
    ⟨0, [⟨62,499⟩]⟩, ⟨26, [⟨67,499⟩]⟩,
    ⟨39, [⟨0,14⟩, ⟨72,498⟩]⟩, ⟨50, [⟨0,30⟩, ⟨77,497⟩]⟩,
    ⟨59, [⟨0,40⟩, ⟨82,497⟩]⟩, ⟨68, [⟨0,48⟩, ⟨86,496⟩]⟩,
    ⟨76, [⟨0,55⟩, ⟨90,495⟩]⟩, ⟨84, [⟨0,62⟩, ⟨94,494⟩]⟩,
    ⟨92, [⟨0,69⟩, ⟨96,493⟩]⟩, ⟨100, [⟨0,76⟩, ⟨96,491⟩]⟩,
    ⟨107, [⟨0,85⟩, ⟨96,120⟩, ⟨120,490⟩]⟩, ⟨114, [⟨0,48⟩, ⟨48,96⟩, ⟨96,120⟩, ⟨120,489⟩]⟩,
    ⟨121, [⟨0,96⟩, ⟨96,120⟩, ⟨120,487⟩]⟩, ⟨128, [⟨0,96⟩, ⟨96,120⟩, ⟨120,486⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,120⟩, ⟨120,484⟩]⟩, ⟨141, [⟨0,96⟩, ⟨96,144⟩, ⟨144,483⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,481⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,479⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,144⟩, ⟨144,477⟩]⟩, ⟨167, [⟨0,144⟩, ⟨144,476⟩]⟩,
    ⟨173, [⟨0,144⟩, ⟨144,474⟩]⟩,
    ⟨178, [⟨0,144⟩, ⟨144,472⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row055 : Segment quarter 55 0 512 147964 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment055_000 segment055_032) (Segment.join segment055_064 segment055_096)) (Segment.join (Segment.join segment055_128 segment055_160) (Segment.join segment055_192 segment055_224))) (Segment.join (Segment.join (Segment.join segment055_256 segment055_288) (Segment.join segment055_320 segment055_352)) (Segment.join (Segment.join segment055_384 segment055_416) (Segment.join segment055_448 segment055_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(48:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+48
  have hk0 : 48 ≤ k := by dsimp [k]; omega
  have hk1 : k < 56 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row048,by decide⟩
    · exact ⟨_,row049,by decide⟩
    · exact ⟨_,row050,by decide⟩
    · exact ⟨_,row051,by decide⟩
    · exact ⟨_,row052,by decide⟩
    · exact ⟨_,row053,by decide⟩
    · exact ⟨_,row054,by decide⟩
    · exact ⟨_,row055,by decide⟩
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

