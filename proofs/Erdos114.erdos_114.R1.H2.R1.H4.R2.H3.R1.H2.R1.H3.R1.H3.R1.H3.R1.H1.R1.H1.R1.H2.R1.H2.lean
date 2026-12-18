import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.lean (LTS 9157994). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.lean (via LTS Wiki)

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
theorem segment040_000 : Segment quarter 40 0 32 21430 :=
  Segment.checked 0 32 21430 [
    ⟨139, [⟨0,96⟩, ⟨96,144⟩, ⟨144,488⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,487⟩]⟩,
    ⟨151, [⟨0,144⟩, ⟨144,485⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩, ⟨169, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩,
    ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩, ⟨181, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩,
    ⟨186, [⟨0,96⟩, ⟨96,192⟩, ⟨192,473⟩]⟩, ⟨192, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨197, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨202, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨207, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨212, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,413⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,406⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_032 : Segment quarter 40 32 64 19378 :=
  Segment.checked 32 64 19378 [
    ⟨276, [⟨0,192⟩, ⟨192,402⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,398⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,379⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,375⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,371⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,362⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,353⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,349⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨279, [⟨0,312⟩, ⟨312,335⟩]⟩, ⟨277, [⟨0,312⟩, ⟨312,331⟩]⟩,
    ⟨275, [⟨0,312⟩, ⟨312,326⟩]⟩, ⟨273, [⟨0,318⟩, ⟨318,321⟩]⟩,
    ⟨271, [⟨0,316⟩]⟩, ⟨269, [⟨0,311⟩]⟩,
    ⟨266, [⟨0,306⟩]⟩, ⟨263, [⟨0,301⟩]⟩,
    ⟨260, [⟨0,296⟩]⟩, ⟨257, [⟨0,291⟩]⟩,
    ⟨253, [⟨0,285⟩]⟩, ⟨249, [⟨0,280⟩]⟩,
    ⟨245, [⟨0,274⟩]⟩, ⟨241, [⟨0,269⟩]⟩,
    ⟨237, [⟨0,263⟩]⟩,
    ⟨232, [⟨0,257⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_064 : Segment quarter 40 64 96 7587 :=
  Segment.checked 64 96 7587 [
    ⟨228, [⟨0,251⟩]⟩, ⟨223, [⟨0,245⟩]⟩,
    ⟨217, [⟨0,239⟩]⟩, ⟨212, [⟨0,232⟩]⟩,
    ⟨206, [⟨0,226⟩]⟩, ⟨200, [⟨0,219⟩]⟩,
    ⟨194, [⟨0,212⟩]⟩, ⟨187, [⟨0,205⟩]⟩,
    ⟨180, [⟨0,198⟩]⟩, ⟨173, [⟨0,190⟩]⟩,
    ⟨165, [⟨0,182⟩]⟩, ⟨157, [⟨0,173⟩]⟩,
    ⟨149, [⟨0,165⟩]⟩, ⟨140, [⟨0,155⟩]⟩,
    ⟨131, [⟨0,145⟩]⟩, ⟨121, [⟨0,134⟩]⟩,
    ⟨110, [⟨0,122⟩]⟩, ⟨98, [⟨0,109⟩]⟩,
    ⟨84, [⟨0,94⟩]⟩, ⟨68, [⟨0,77⟩]⟩,
    ⟨48, [⟨0,53⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨230,276⟩]⟩,
    ⟨0, [⟨218,286⟩]⟩, ⟨0, [⟨208,293⟩]⟩,
    ⟨0, [⟨200,299⟩]⟩, ⟨0, [⟨192,305⟩]⟩,
    ⟨0, [⟨185,309⟩]⟩,
    ⟨0, [⟨179,314⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_096 : Segment quarter 40 96 128 7887 :=
  Segment.checked 96 128 7887 [
    ⟨0, [⟨172,317⟩]⟩, ⟨0, [⟨166,321⟩]⟩,
    ⟨0, [⟨161,324⟩]⟩, ⟨0, [⟨155,327⟩]⟩,
    ⟨0, [⟨149,330⟩]⟩, ⟨0, [⟨144,332⟩]⟩,
    ⟨0, [⟨139,334⟩]⟩, ⟨0, [⟨134,337⟩]⟩,
    ⟨0, [⟨129,339⟩]⟩, ⟨0, [⟨124,341⟩]⟩,
    ⟨0, [⟨119,342⟩]⟩, ⟨0, [⟨114,344⟩]⟩,
    ⟨0, [⟨110,345⟩]⟩, ⟨0, [⟨105,347⟩]⟩,
    ⟨0, [⟨101,348⟩]⟩, ⟨0, [⟨96,349⟩]⟩,
    ⟨0, [⟨92,350⟩]⟩, ⟨0, [⟨88,351⟩]⟩,
    ⟨0, [⟨83,351⟩]⟩, ⟨0, [⟨79,352⟩]⟩,
    ⟨0, [⟨75,352⟩]⟩, ⟨0, [⟨71,353⟩]⟩,
    ⟨0, [⟨67,353⟩]⟩, ⟨0, [⟨64,353⟩]⟩,
    ⟨0, [⟨60,353⟩]⟩, ⟨0, [⟨56,353⟩]⟩,
    ⟨0, [⟨53,353⟩]⟩, ⟨0, [⟨49,352⟩]⟩,
    ⟨0, [⟨46,352⟩]⟩, ⟨0, [⟨43,351⟩]⟩,
    ⟨0, [⟨40,351⟩]⟩,
    ⟨0, [⟨36,350⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_128 : Segment quarter 40 128 160 11367 :=
  Segment.checked 128 160 11367 [
    ⟨0, [⟨33,349⟩]⟩, ⟨0, [⟨31,348⟩]⟩,
    ⟨0, [⟨28,347⟩]⟩, ⟨0, [⟨25,346⟩]⟩,
    ⟨0, [⟨23,345⟩]⟩, ⟨0, [⟨20,343⟩]⟩,
    ⟨0, [⟨18,342⟩]⟩, ⟨0, [⟨16,340⟩]⟩,
    ⟨0, [⟨14,339⟩]⟩, ⟨0, [⟨12,337⟩]⟩,
    ⟨0, [⟨11,335⟩]⟩, ⟨0, [⟨10,333⟩]⟩,
    ⟨0, [⟨9,331⟩]⟩, ⟨0, [⟨8,329⟩]⟩,
    ⟨0, [⟨8,327⟩]⟩, ⟨0, [⟨8,324⟩]⟩,
    ⟨0, [⟨8,322⟩]⟩, ⟨39, [⟨8,319⟩]⟩,
    ⟨55, [⟨8,316⟩]⟩, ⟨67, [⟨8,313⟩]⟩,
    ⟨77, [⟨7,310⟩]⟩, ⟨86, [⟨6,307⟩]⟩,
    ⟨94, [⟨3,304⟩]⟩, ⟨101, [⟨0,301⟩]⟩,
    ⟨107, [⟨0,297⟩]⟩, ⟨113, [⟨0,294⟩]⟩,
    ⟨118, [⟨0,290⟩]⟩, ⟨122, [⟨0,287⟩]⟩,
    ⟨127, [⟨0,283⟩]⟩, ⟨130, [⟨0,279⟩]⟩,
    ⟨134, [⟨0,275⟩]⟩,
    ⟨137, [⟨0,270⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_160 : Segment quarter 40 160 192 8449 :=
  Segment.checked 160 192 8449 [
    ⟨139, [⟨0,266⟩]⟩, ⟨142, [⟨0,261⟩]⟩,
    ⟨144, [⟨0,257⟩]⟩, ⟨145, [⟨0,252⟩]⟩,
    ⟨147, [⟨0,247⟩]⟩, ⟨148, [⟨0,242⟩]⟩,
    ⟨148, [⟨0,237⟩]⟩, ⟨149, [⟨0,231⟩]⟩,
    ⟨148, [⟨0,226⟩]⟩, ⟨148, [⟨0,220⟩]⟩,
    ⟨146, [⟨0,214⟩]⟩, ⟨145, [⟨0,208⟩]⟩,
    ⟨143, [⟨0,202⟩]⟩, ⟨141, [⟨0,195⟩]⟩,
    ⟨138, [⟨0,188⟩]⟩, ⟨135, [⟨0,181⟩]⟩,
    ⟨131, [⟨0,173⟩]⟩, ⟨127, [⟨0,165⟩]⟩,
    ⟨123, [⟨0,157⟩]⟩, ⟨117, [⟨0,148⟩]⟩,
    ⟨111, [⟨0,139⟩]⟩, ⟨105, [⟨0,129⟩]⟩,
    ⟨97, [⟨0,118⟩]⟩, ⟨89, [⟨0,107⟩]⟩,
    ⟨79, [⟨0,93⟩]⟩, ⟨67, [⟨0,78⟩]⟩,
    ⟨51, [⟨0,58⟩]⟩, ⟨27, [⟨0,27⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_192 : Segment quarter 40 192 224 0 :=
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
theorem segment040_224 : Segment quarter 40 224 256 0 :=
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
theorem segment040_256 : Segment quarter 40 256 288 0 :=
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
theorem segment040_288 : Segment quarter 40 288 320 4898 :=
  Segment.checked 288 320 4898 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨28, [⟨0,16⟩]⟩, ⟨42, [⟨0,44⟩]⟩,
    ⟨52, [⟨0,60⟩]⟩, ⟨59, [⟨0,72⟩]⟩,
    ⟨65, [⟨0,82⟩]⟩, ⟨70, [⟨0,91⟩]⟩,
    ⟨73, [⟨0,99⟩]⟩, ⟨76, [⟨0,107⟩]⟩,
    ⟨78, [⟨0,114⟩]⟩, ⟨79, [⟨0,120⟩]⟩,
    ⟨79, [⟨0,126⟩]⟩, ⟨79, [⟨0,132⟩]⟩,
    ⟨77, [⟨0,137⟩]⟩, ⟨75, [⟨0,142⟩]⟩,
    ⟨72, [⟨7,147⟩]⟩, ⟨69, [⟨9,151⟩]⟩,
    ⟨64, [⟨11,156⟩]⟩, ⟨59, [⟨11,160⟩]⟩,
    ⟨52, [⟨12,164⟩]⟩, ⟨43, [⟨12,167⟩]⟩,
    ⟨31, [⟨12,171⟩]⟩, ⟨0, [⟨12,174⟩]⟩,
    ⟨0, [⟨12,177⟩]⟩, ⟨0, [⟨11,180⟩]⟩,
    ⟨0, [⟨12,183⟩]⟩, ⟨0, [⟨12,186⟩]⟩,
    ⟨0, [⟨13,188⟩]⟩,
    ⟨0, [⟨14,190⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_320 : Segment quarter 40 320 352 3046 :=
  Segment.checked 320 352 3046 [
    ⟨0, [⟨16,192⟩]⟩, ⟨0, [⟨18,194⟩]⟩,
    ⟨0, [⟨20,196⟩]⟩, ⟨0, [⟨23,197⟩]⟩,
    ⟨0, [⟨26,199⟩]⟩, ⟨0, [⟨29,200⟩]⟩,
    ⟨0, [⟨33,201⟩]⟩, ⟨0, [⟨36,201⟩]⟩,
    ⟨0, [⟨40,202⟩]⟩, ⟨0, [⟨44,202⟩]⟩,
    ⟨0, [⟨49,202⟩]⟩, ⟨0, [⟨53,202⟩]⟩,
    ⟨0, [⟨58,201⟩]⟩, ⟨0, [⟨63,201⟩]⟩,
    ⟨0, [⟨69,199⟩]⟩, ⟨0, [⟨75,198⟩]⟩,
    ⟨0, [⟨81,196⟩]⟩, ⟨0, [⟨88,193⟩]⟩,
    ⟨0, [⟨95,190⟩]⟩, ⟨0, [⟨103,186⟩]⟩,
    ⟨0, [⟨113,180⟩]⟩, ⟨0, [⟨126,172⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_352 : Segment quarter 40 352 384 0 :=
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
theorem segment040_384 : Segment quarter 40 384 416 7498 :=
  Segment.checked 384 416 7498 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨32, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨95, [⟨0,108⟩]⟩,
    ⟨108, [⟨0,124⟩]⟩, ⟨119, [⟨0,137⟩]⟩,
    ⟨130, [⟨0,149⟩]⟩, ⟨140, [⟨0,161⟩]⟩,
    ⟨149, [⟨0,171⟩]⟩, ⟨157, [⟨0,181⟩]⟩,
    ⟨165, [⟨0,191⟩]⟩, ⟨172, [⟨0,200⟩]⟩,
    ⟨179, [⟨0,209⟩]⟩, ⟨185, [⟨0,217⟩]⟩,
    ⟨192, [⟨0,225⟩]⟩, ⟨197, [⟨0,233⟩]⟩,
    ⟨203, [⟨0,240⟩]⟩, ⟨208, [⟨0,248⟩]⟩,
    ⟨213, [⟨0,255⟩]⟩, ⟨218, [⟨0,262⟩]⟩,
    ⟨222, [⟨0,268⟩]⟩,
    ⟨226, [⟨0,275⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_416 : Segment quarter 40 416 448 19513 :=
  Segment.checked 416 448 19513 [
    ⟨230, [⟨0,281⟩]⟩, ⟨233, [⟨0,287⟩]⟩,
    ⟨237, [⟨0,294⟩]⟩, ⟨240, [⟨0,300⟩]⟩,
    ⟨242, [⟨0,305⟩]⟩, ⟨245, [⟨0,311⟩]⟩,
    ⟨247, [⟨0,317⟩]⟩, ⟨249, [⟨0,322⟩]⟩,
    ⟨251, [⟨0,328⟩]⟩, ⟨253, [⟨0,333⟩]⟩,
    ⟨254, [⟨0,338⟩]⟩, ⟨256, [⟨0,343⟩]⟩,
    ⟨257, [⟨0,348⟩]⟩, ⟨257, [⟨0,353⟩]⟩,
    ⟨258, [⟨0,358⟩]⟩, ⟨258, [⟨0,363⟩]⟩,
    ⟨258, [⟨0,368⟩]⟩, ⟨258, [⟨0,372⟩]⟩,
    ⟨257, [⟨0,377⟩]⟩, ⟨256, [⟨0,381⟩]⟩,
    ⟨255, [⟨0,386⟩]⟩, ⟨254, [⟨0,390⟩]⟩,
    ⟨253, [⟨0,394⟩]⟩, ⟨251, [⟨0,398⟩]⟩,
    ⟨250, [⟨0,402⟩]⟩, ⟨248, [⟨0,406⟩]⟩,
    ⟨246, [⟨0,410⟩]⟩, ⟨243, [⟨0,414⟩]⟩,
    ⟨241, [⟨0,418⟩]⟩, ⟨238, [⟨0,421⟩]⟩,
    ⟨235, [⟨0,425⟩]⟩,
    ⟨232, [⟨0,428⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_448 : Segment quarter 40 448 480 19993 :=
  Segment.checked 448 480 19993 [
    ⟨229, [⟨0,432⟩]⟩, ⟨226, [⟨0,435⟩]⟩,
    ⟨222, [⟨0,438⟩]⟩, ⟨219, [⟨0,441⟩]⟩,
    ⟨215, [⟨0,445⟩]⟩, ⟨211, [⟨0,448⟩]⟩,
    ⟨207, [⟨0,451⟩]⟩, ⟨202, [⟨0,453⟩]⟩,
    ⟨198, [⟨0,456⟩]⟩, ⟨193, [⟨0,459⟩]⟩,
    ⟨189, [⟨0,462⟩]⟩, ⟨184, [⟨0,464⟩]⟩,
    ⟨179, [⟨0,467⟩]⟩, ⟨174, [⟨0,469⟩]⟩,
    ⟨168, [⟨0,472⟩]⟩, ⟨163, [⟨0,474⟩]⟩,
    ⟨157, [⟨0,476⟩]⟩, ⟨152, [⟨0,478⟩]⟩,
    ⟨146, [⟨0,480⟩]⟩, ⟨140, [⟨0,482⟩]⟩,
    ⟨134, [⟨0,484⟩]⟩, ⟨128, [⟨0,486⟩]⟩,
    ⟨121, [⟨0,488⟩]⟩, ⟨115, [⟨0,489⟩]⟩,
    ⟨108, [⟨0,491⟩]⟩, ⟨102, [⟨0,492⟩]⟩,
    ⟨95, [⟨0,494⟩]⟩, ⟨88, [⟨0,495⟩]⟩,
    ⟨81, [⟨0,496⟩]⟩, ⟨73, [⟨11,498⟩]⟩,
    ⟨66, [⟨15,499⟩]⟩,
    ⟨58, [⟨18,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment040_480 : Segment quarter 40 480 512 16499 :=
  Segment.checked 480 512 16499 [
    ⟨50, [⟨19,501⟩]⟩, ⟨41, [⟨20,502⟩]⟩,
    ⟨31, [⟨21,502⟩]⟩, ⟨18, [⟨21,503⟩]⟩,
    ⟨0, [⟨22,504⟩]⟩, ⟨0, [⟨23,504⟩]⟩,
    ⟨0, [⟨24,505⟩]⟩, ⟨0, [⟨25,505⟩]⟩,
    ⟨0, [⟨27,506⟩]⟩, ⟨0, [⟨29,506⟩]⟩,
    ⟨0, [⟨32,506⟩]⟩, ⟨0, [⟨35,506⟩]⟩,
    ⟨0, [⟨39,506⟩]⟩, ⟨0, [⟨43,506⟩]⟩,
    ⟨0, [⟨47,506⟩]⟩, ⟨0, [⟨51,505⟩]⟩,
    ⟨0, [⟨56,505⟩]⟩, ⟨23, [⟨60,504⟩]⟩,
    ⟨34, [⟨65,504⟩]⟩, ⟨44, [⟨0,6⟩, ⟨69,503⟩]⟩,
    ⟨53, [⟨0,24⟩, ⟨73,503⟩]⟩, ⟨61, [⟨0,33⟩, ⟨76,502⟩]⟩,
    ⟨69, [⟨0,42⟩, ⟨79,501⟩]⟩, ⟨76, [⟨0,50⟩, ⟨81,500⟩]⟩,
    ⟨84, [⟨0,57⟩, ⟨81,499⟩]⟩, ⟨91, [⟨0,66⟩, ⟨81,498⟩]⟩,
    ⟨98, [⟨0,72⟩, ⟨72,84⟩, ⟨84,192⟩, ⟨192,497⟩]⟩, ⟨105, [⟨0,72⟩, ⟨72,96⟩, ⟨96,496⟩]⟩,
    ⟨112, [⟨0,48⟩, ⟨48,96⟩, ⟨96,494⟩]⟩, ⟨119, [⟨0,96⟩, ⟨96,384⟩, ⟨384,493⟩]⟩,
    ⟨126, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row040 : Segment quarter 40 0 512 147545 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment040_000 segment040_032) (Segment.join segment040_064 segment040_096)) (Segment.join (Segment.join segment040_128 segment040_160) (Segment.join segment040_192 segment040_224))) (Segment.join (Segment.join (Segment.join segment040_256 segment040_288) (Segment.join segment040_320 segment040_352)) (Segment.join (Segment.join segment040_384 segment040_416) (Segment.join segment040_448 segment040_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_000 : Segment quarter 41 0 32 21456 :=
  Segment.checked 0 32 21456 [
    ⟨142, [⟨0,96⟩, ⟨96,144⟩, ⟨144,487⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩,
    ⟨154, [⟨0,144⟩, ⟨144,484⟩]⟩, ⟨160, [⟨0,144⟩, ⟨144,482⟩]⟩,
    ⟨166, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩, ⟨172, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩,
    ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩, ⟨184, [⟨0,96⟩, ⟨96,192⟩, ⟨192,474⟩]⟩,
    ⟨189, [⟨0,96⟩, ⟨96,192⟩, ⟨192,472⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨255, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,421⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,418⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,404⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_032 : Segment quarter 41 32 64 19290 :=
  Segment.checked 32 64 19290 [
    ⟨277, [⟨0,192⟩, ⟨192,400⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,396⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,392⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,377⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,364⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,355⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,351⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨278, [⟨0,312⟩, ⟨312,333⟩]⟩, ⟨277, [⟨0,312⟩, ⟨312,328⟩]⟩,
    ⟨275, [⟨0,318⟩, ⟨318,323⟩]⟩, ⟨273, [⟨0,318⟩, ⟨318,319⟩]⟩,
    ⟨270, [⟨0,314⟩]⟩, ⟨268, [⟨0,309⟩]⟩,
    ⟨265, [⟨0,304⟩]⟩, ⟨262, [⟨0,299⟩]⟩,
    ⟨259, [⟨0,293⟩]⟩, ⟨255, [⟨0,288⟩]⟩,
    ⟨252, [⟨0,283⟩]⟩, ⟨248, [⟨0,277⟩]⟩,
    ⟨244, [⟨0,272⟩]⟩, ⟨240, [⟨0,266⟩]⟩,
    ⟨235, [⟨0,260⟩]⟩,
    ⟨230, [⟨0,254⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_064 : Segment quarter 41 64 96 7546 :=
  Segment.checked 64 96 7546 [
    ⟨225, [⟨0,248⟩]⟩, ⟨220, [⟨0,242⟩]⟩,
    ⟨215, [⟨0,236⟩]⟩, ⟨209, [⟨0,229⟩]⟩,
    ⟨203, [⟨0,223⟩]⟩, ⟨197, [⟨0,216⟩]⟩,
    ⟨191, [⟨0,209⟩]⟩, ⟨184, [⟨0,202⟩]⟩,
    ⟨177, [⟨0,194⟩]⟩, ⟨170, [⟨0,186⟩]⟩,
    ⟨162, [⟨0,178⟩]⟩, ⟨154, [⟨0,170⟩]⟩,
    ⟨145, [⟨0,161⟩]⟩, ⟨136, [⟨0,151⟩]⟩,
    ⟨127, [⟨0,141⟩]⟩, ⟨116, [⟨0,129⟩]⟩,
    ⟨105, [⟨0,117⟩]⟩, ⟨92, [⟨0,104⟩]⟩,
    ⟨78, [⟨0,88⟩]⟩, ⟨61, [⟨0,68⟩]⟩,
    ⟨36, [⟨0,40⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨231,277⟩]⟩, ⟨0, [⟨219,287⟩]⟩,
    ⟨0, [⟨209,294⟩]⟩, ⟨0, [⟨201,300⟩]⟩,
    ⟨0, [⟨194,306⟩]⟩, ⟨0, [⟨187,310⟩]⟩,
    ⟨0, [⟨180,314⟩]⟩,
    ⟨0, [⟨174,318⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_096 : Segment quarter 41 96 128 8063 :=
  Segment.checked 96 128 8063 [
    ⟨0, [⟨168,322⟩]⟩, ⟨0, [⟨162,325⟩]⟩,
    ⟨0, [⟨156,328⟩]⟩, ⟨0, [⟨151,331⟩]⟩,
    ⟨0, [⟨145,333⟩]⟩, ⟨0, [⟨140,335⟩]⟩,
    ⟨0, [⟨135,338⟩]⟩, ⟨0, [⟨130,340⟩]⟩,
    ⟨0, [⟨125,342⟩]⟩, ⟨0, [⟨120,343⟩]⟩,
    ⟨0, [⟨116,345⟩]⟩, ⟨0, [⟨111,346⟩]⟩,
    ⟨0, [⟨106,348⟩]⟩, ⟨0, [⟨102,349⟩]⟩,
    ⟨0, [⟨97,350⟩]⟩, ⟨0, [⟨93,351⟩]⟩,
    ⟨0, [⟨89,352⟩]⟩, ⟨0, [⟨85,353⟩]⟩,
    ⟨0, [⟨81,353⟩]⟩, ⟨0, [⟨76,354⟩]⟩,
    ⟨0, [⟨73,354⟩]⟩, ⟨0, [⟨69,355⟩]⟩,
    ⟨0, [⟨65,355⟩]⟩, ⟨0, [⟨61,355⟩]⟩,
    ⟨0, [⟨57,355⟩]⟩, ⟨0, [⟨54,354⟩]⟩,
    ⟨0, [⟨50,354⟩]⟩, ⟨0, [⟨47,354⟩]⟩,
    ⟨0, [⟨44,353⟩]⟩, ⟨0, [⟨41,353⟩]⟩,
    ⟨0, [⟨37,352⟩]⟩,
    ⟨0, [⟨34,351⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_128 : Segment quarter 41 128 160 11491 :=
  Segment.checked 128 160 11491 [
    ⟨0, [⟨31,350⟩]⟩, ⟨0, [⟨29,349⟩]⟩,
    ⟨0, [⟨26,348⟩]⟩, ⟨0, [⟨23,347⟩]⟩,
    ⟨0, [⟨21,345⟩]⟩, ⟨0, [⟨19,344⟩]⟩,
    ⟨0, [⟨17,342⟩]⟩, ⟨0, [⟨15,341⟩]⟩,
    ⟨0, [⟨13,339⟩]⟩, ⟨0, [⟨11,337⟩]⟩,
    ⟨0, [⟨10,335⟩]⟩, ⟨0, [⟨9,333⟩]⟩,
    ⟨0, [⟨8,331⟩]⟩, ⟨0, [⟨8,329⟩]⟩,
    ⟨0, [⟨8,327⟩]⟩, ⟨0, [⟨8,324⟩]⟩,
    ⟨31, [⟨8,322⟩]⟩, ⟨50, [⟨8,319⟩]⟩,
    ⟨63, [⟨8,316⟩]⟩, ⟨74, [⟨7,313⟩]⟩,
    ⟨83, [⟨6,310⟩]⟩, ⟨92, [⟨4,307⟩]⟩,
    ⟨99, [⟨0,304⟩]⟩, ⟨105, [⟨0,300⟩]⟩,
    ⟨111, [⟨0,297⟩]⟩, ⟨116, [⟨0,293⟩]⟩,
    ⟨121, [⟨0,290⟩]⟩, ⟨125, [⟨0,286⟩]⟩,
    ⟨129, [⟨0,282⟩]⟩, ⟨133, [⟨0,278⟩]⟩,
    ⟨136, [⟨0,274⟩]⟩,
    ⟨139, [⟨0,269⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_160 : Segment quarter 41 160 192 8291 :=
  Segment.checked 160 192 8291 [
    ⟨141, [⟨0,265⟩]⟩, ⟨144, [⟨0,260⟩]⟩,
    ⟨145, [⟨0,256⟩]⟩, ⟨147, [⟨0,251⟩]⟩,
    ⟨148, [⟨0,246⟩]⟩, ⟨149, [⟨0,241⟩]⟩,
    ⟨149, [⟨0,235⟩]⟩, ⟨149, [⟨0,230⟩]⟩,
    ⟨149, [⟨0,224⟩]⟩, ⟨148, [⟨0,218⟩]⟩,
    ⟨147, [⟨0,212⟩]⟩, ⟨145, [⟨0,206⟩]⟩,
    ⟨143, [⟨0,199⟩]⟩, ⟨140, [⟨0,193⟩]⟩,
    ⟨137, [⟨0,186⟩]⟩, ⟨134, [⟨0,178⟩]⟩,
    ⟨130, [⟨0,171⟩]⟩, ⟨126, [⟨0,163⟩]⟩,
    ⟨121, [⟨0,154⟩]⟩, ⟨115, [⟨0,145⟩]⟩,
    ⟨109, [⟨0,136⟩]⟩, ⟨102, [⟨0,125⟩]⟩,
    ⟨94, [⟨0,114⟩]⟩, ⟨85, [⟨0,102⟩]⟩,
    ⟨74, [⟨0,87⟩]⟩, ⟨61, [⟨0,71⟩]⟩,
    ⟨43, [⟨0,48⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_192 : Segment quarter 41 192 224 0 :=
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
theorem segment041_224 : Segment quarter 41 224 256 0 :=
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
theorem segment041_256 : Segment quarter 41 256 288 0 :=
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
theorem segment041_288 : Segment quarter 41 288 320 4915 :=
  Segment.checked 288 320 4915 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨13, []⟩,
    ⟨35, [⟨0,30⟩]⟩, ⟨46, [⟨0,51⟩]⟩,
    ⟨55, [⟨0,64⟩]⟩, ⟨61, [⟨0,76⟩]⟩,
    ⟨66, [⟨0,85⟩]⟩, ⟨71, [⟨0,94⟩]⟩,
    ⟨74, [⟨0,102⟩]⟩, ⟨76, [⟨0,109⟩]⟩,
    ⟨78, [⟨0,115⟩]⟩, ⟨79, [⟨0,122⟩]⟩,
    ⟨78, [⟨0,127⟩]⟩, ⟨77, [⟨0,133⟩]⟩,
    ⟨75, [⟨0,138⟩]⟩, ⟨73, [⟨6,143⟩]⟩,
    ⟨70, [⟨9,148⟩]⟩, ⟨66, [⟨10,152⟩]⟩,
    ⟨61, [⟨11,156⟩]⟩, ⟨54, [⟨12,160⟩]⟩,
    ⟨46, [⟨12,164⟩]⟩, ⟨35, [⟨12,168⟩]⟩,
    ⟨17, [⟨12,171⟩]⟩, ⟨0, [⟨12,174⟩]⟩,
    ⟨0, [⟨12,177⟩]⟩, ⟨0, [⟨12,180⟩]⟩,
    ⟨0, [⟨12,183⟩]⟩, ⟨0, [⟨13,185⟩]⟩,
    ⟨0, [⟨14,187⟩]⟩,
    ⟨0, [⟨16,190⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_320 : Segment quarter 41 320 352 2848 :=
  Segment.checked 320 352 2848 [
    ⟨0, [⟨18,191⟩]⟩, ⟨0, [⟨20,193⟩]⟩,
    ⟨0, [⟨22,195⟩]⟩, ⟨0, [⟨25,196⟩]⟩,
    ⟨0, [⟨28,197⟩]⟩, ⟨0, [⟨32,198⟩]⟩,
    ⟨0, [⟨35,199⟩]⟩, ⟨0, [⟨39,200⟩]⟩,
    ⟨0, [⟨43,200⟩]⟩, ⟨0, [⟨47,200⟩]⟩,
    ⟨0, [⟨52,200⟩]⟩, ⟨0, [⟨57,199⟩]⟩,
    ⟨0, [⟨62,199⟩]⟩, ⟨0, [⟨67,197⟩]⟩,
    ⟨0, [⟨73,196⟩]⟩, ⟨0, [⟨79,194⟩]⟩,
    ⟨0, [⟨86,191⟩]⟩, ⟨0, [⟨94,188⟩]⟩,
    ⟨0, [⟨102,184⟩]⟩, ⟨0, [⟨112,178⟩]⟩,
    ⟨0, [⟨124,170⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_352 : Segment quarter 41 352 384 0 :=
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
theorem segment041_384 : Segment quarter 41 384 416 7684 :=
  Segment.checked 384 416 7684 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨69, [⟨0,78⟩]⟩,
    ⟨86, [⟨0,98⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨113, [⟨0,129⟩]⟩, ⟨124, [⟨0,142⟩]⟩,
    ⟨134, [⟨0,154⟩]⟩, ⟨143, [⟨0,165⟩]⟩,
    ⟨152, [⟨0,176⟩]⟩, ⟨160, [⟨0,185⟩]⟩,
    ⟨168, [⟨0,195⟩]⟩, ⟨175, [⟨0,204⟩]⟩,
    ⟨182, [⟨0,212⟩]⟩, ⟨188, [⟨0,220⟩]⟩,
    ⟨194, [⟨0,228⟩]⟩, ⟨200, [⟨0,236⟩]⟩,
    ⟨205, [⟨0,243⟩]⟩, ⟨210, [⟨0,251⟩]⟩,
    ⟨215, [⟨0,258⟩]⟩, ⟨219, [⟨0,264⟩]⟩,
    ⟨223, [⟨0,271⟩]⟩,
    ⟨227, [⟨0,277⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_416 : Segment quarter 41 416 448 19566 :=
  Segment.checked 416 448 19566 [
    ⟨231, [⟨0,284⟩]⟩, ⟨234, [⟨0,290⟩]⟩,
    ⟨238, [⟨0,296⟩]⟩, ⟨241, [⟨0,302⟩]⟩,
    ⟨243, [⟨0,308⟩]⟩, ⟨246, [⟨0,314⟩]⟩,
    ⟨248, [⟨0,319⟩]⟩, ⟨250, [⟨0,325⟩]⟩,
    ⟨252, [⟨0,330⟩]⟩, ⟨253, [⟨0,335⟩]⟩,
    ⟨255, [⟨0,340⟩]⟩, ⟨256, [⟨0,346⟩]⟩,
    ⟨257, [⟨0,351⟩]⟩, ⟨257, [⟨0,355⟩]⟩,
    ⟨257, [⟨0,360⟩]⟩, ⟨258, [⟨0,365⟩]⟩,
    ⟨257, [⟨0,370⟩]⟩, ⟨257, [⟨0,374⟩]⟩,
    ⟨256, [⟨0,379⟩]⟩, ⟨255, [⟨0,383⟩]⟩,
    ⟨254, [⟨0,387⟩]⟩, ⟨253, [⟨0,392⟩]⟩,
    ⟨252, [⟨0,396⟩]⟩, ⟨250, [⟨0,400⟩]⟩,
    ⟨248, [⟨0,404⟩]⟩, ⟨246, [⟨0,408⟩]⟩,
    ⟨244, [⟨0,412⟩]⟩, ⟨242, [⟨0,415⟩]⟩,
    ⟨239, [⟨0,419⟩]⟩, ⟨236, [⟨0,423⟩]⟩,
    ⟨233, [⟨0,426⟩]⟩,
    ⟨230, [⟨0,430⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_448 : Segment quarter 41 448 480 19901 :=
  Segment.checked 448 480 19901 [
    ⟨227, [⟨0,433⟩]⟩, ⟨224, [⟨0,436⟩]⟩,
    ⟨220, [⟨0,440⟩]⟩, ⟨216, [⟨0,443⟩]⟩,
    ⟨213, [⟨0,446⟩]⟩, ⟨208, [⟨0,449⟩]⟩,
    ⟨204, [⟨0,452⟩]⟩, ⟨200, [⟨0,455⟩]⟩,
    ⟨195, [⟨0,457⟩]⟩, ⟨191, [⟨0,460⟩]⟩,
    ⟨186, [⟨0,463⟩]⟩, ⟨181, [⟨0,465⟩]⟩,
    ⟨176, [⟨0,468⟩]⟩, ⟨171, [⟨0,470⟩]⟩,
    ⟨165, [⟨0,472⟩]⟩, ⟨160, [⟨0,475⟩]⟩,
    ⟨154, [⟨0,477⟩]⟩, ⟨148, [⟨0,479⟩]⟩,
    ⟨142, [⟨0,481⟩]⟩, ⟨136, [⟨0,483⟩]⟩,
    ⟨130, [⟨0,485⟩]⟩, ⟨124, [⟨0,486⟩]⟩,
    ⟨118, [⟨0,488⟩]⟩, ⟨111, [⟨0,490⟩]⟩,
    ⟨105, [⟨0,491⟩]⟩, ⟨98, [⟨0,493⟩]⟩,
    ⟨91, [⟨0,494⟩]⟩, ⟨84, [⟨0,496⟩]⟩,
    ⟨76, [⟨8,497⟩]⟩, ⟨69, [⟨14,498⟩]⟩,
    ⟨61, [⟨17,499⟩]⟩,
    ⟨53, [⟨18,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment041_480 : Segment quarter 41 480 512 16518 :=
  Segment.checked 480 512 16518 [
    ⟨44, [⟨19,501⟩]⟩, ⟨35, [⟨20,502⟩]⟩,
    ⟨23, [⟨21,503⟩]⟩, ⟨0, [⟨21,503⟩]⟩,
    ⟨0, [⟨22,504⟩]⟩, ⟨0, [⟨23,504⟩]⟩,
    ⟨0, [⟨24,505⟩]⟩, ⟨0, [⟨26,505⟩]⟩,
    ⟨0, [⟨28,505⟩]⟩, ⟨0, [⟨30,506⟩]⟩,
    ⟨0, [⟨33,506⟩]⟩, ⟨0, [⟨37,506⟩]⟩,
    ⟨0, [⟨40,506⟩]⟩, ⟨0, [⟨45,505⟩]⟩,
    ⟨0, [⟨49,505⟩]⟩, ⟨0, [⟨54,505⟩]⟩,
    ⟨13, [⟨58,504⟩]⟩, ⟨28, [⟨63,504⟩]⟩,
    ⟨39, [⟨67,503⟩]⟩, ⟨48, [⟨0,17⟩, ⟨71,503⟩]⟩,
    ⟨56, [⟨0,29⟩, ⟨75,502⟩]⟩, ⟨65, [⟨0,38⟩, ⟨78,501⟩]⟩,
    ⟨72, [⟨0,46⟩, ⟨81,500⟩]⟩, ⟨80, [⟨0,53⟩, ⟨83,499⟩]⟩,
    ⟨87, [⟨0,61⟩, ⟨83,498⟩]⟩, ⟨95, [⟨0,71⟩, ⟨81,96⟩, ⟨96,497⟩]⟩,
    ⟨102, [⟨0,72⟩, ⟨72,84⟩, ⟨84,96⟩, ⟨96,496⟩]⟩, ⟨109, [⟨0,72⟩, ⟨72,96⟩, ⟨96,495⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨122, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,144⟩, ⟨144,489⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row041 : Segment quarter 41 0 512 147569 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment041_000 segment041_032) (Segment.join segment041_064 segment041_096)) (Segment.join (Segment.join segment041_128 segment041_160) (Segment.join segment041_192 segment041_224))) (Segment.join (Segment.join (Segment.join segment041_256 segment041_288) (Segment.join segment041_320 segment041_352)) (Segment.join (Segment.join segment041_384 segment041_416) (Segment.join segment041_448 segment041_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_000 : Segment quarter 42 0 32 21477 :=
  Segment.checked 0 32 21477 [
    ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩, ⟨151, [⟨0,144⟩, ⟨144,484⟩]⟩,
    ⟨157, [⟨0,144⟩, ⟨144,483⟩]⟩, ⟨164, [⟨0,144⟩, ⟨144,481⟩]⟩,
    ⟨169, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩, ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩,
    ⟨181, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩, ⟨186, [⟨0,96⟩, ⟨96,192⟩, ⟨192,473⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨197, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨202, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨207, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,419⟩]⟩, ⟨268, [⟨0,192⟩, ⟨192,416⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,402⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_032 : Segment quarter 42 32 64 19187 :=
  Segment.checked 32 64 19187 [
    ⟨278, [⟨0,192⟩, ⟨192,398⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,394⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,390⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,386⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,370⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,366⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,362⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨279, [⟨0,312⟩, ⟨312,335⟩]⟩,
    ⟨278, [⟨0,312⟩, ⟨312,330⟩]⟩, ⟨276, [⟨0,312⟩, ⟨312,326⟩]⟩,
    ⟨274, [⟨0,318⟩, ⟨318,321⟩]⟩, ⟨272, [⟨0,316⟩]⟩,
    ⟨269, [⟨0,311⟩]⟩, ⟨267, [⟨0,306⟩]⟩,
    ⟨264, [⟨0,301⟩]⟩, ⟨261, [⟨0,296⟩]⟩,
    ⟨257, [⟨0,291⟩]⟩, ⟨254, [⟨0,285⟩]⟩,
    ⟨250, [⟨0,280⟩]⟩, ⟨246, [⟨0,274⟩]⟩,
    ⟨242, [⟨0,269⟩]⟩, ⟨238, [⟨0,263⟩]⟩,
    ⟨233, [⟨0,257⟩]⟩,
    ⟨228, [⟨0,251⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_064 : Segment quarter 42 64 96 7504 :=
  Segment.checked 64 96 7504 [
    ⟨223, [⟨0,245⟩]⟩, ⟨218, [⟨0,239⟩]⟩,
    ⟨213, [⟨0,233⟩]⟩, ⟨207, [⟨0,226⟩]⟩,
    ⟨201, [⟨0,220⟩]⟩, ⟨195, [⟨0,213⟩]⟩,
    ⟨188, [⟨0,206⟩]⟩, ⟨181, [⟨0,198⟩]⟩,
    ⟨174, [⟨0,191⟩]⟩, ⟨167, [⟨0,183⟩]⟩,
    ⟨159, [⟨0,175⟩]⟩, ⟨150, [⟨0,166⟩]⟩,
    ⟨142, [⟨0,157⟩]⟩, ⟨132, [⟨0,147⟩]⟩,
    ⟨122, [⟨0,136⟩]⟩, ⟨112, [⟨0,125⟩]⟩,
    ⟨100, [⟨0,112⟩]⟩, ⟨87, [⟨0,97⟩]⟩,
    ⟨71, [⟨0,80⟩]⟩, ⟨52, [⟨0,58⟩]⟩,
    ⟨20, [⟨0,20⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨232,277⟩]⟩,
    ⟨0, [⟨220,288⟩]⟩, ⟨0, [⟨210,295⟩]⟩,
    ⟨0, [⟨202,301⟩]⟩, ⟨0, [⟨195,306⟩]⟩,
    ⟨0, [⟨188,311⟩]⟩, ⟨0, [⟨181,315⟩]⟩,
    ⟨0, [⟨175,319⟩]⟩,
    ⟨0, [⟨169,323⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_096 : Segment quarter 42 96 128 8231 :=
  Segment.checked 96 128 8231 [
    ⟨0, [⟨163,326⟩]⟩, ⟨0, [⟨157,329⟩]⟩,
    ⟨0, [⟨152,332⟩]⟩, ⟨0, [⟨147,334⟩]⟩,
    ⟨0, [⟨141,337⟩]⟩, ⟨0, [⟨136,339⟩]⟩,
    ⟨0, [⟨131,341⟩]⟩, ⟨0, [⟨126,343⟩]⟩,
    ⟨0, [⟨122,344⟩]⟩, ⟨0, [⟨117,346⟩]⟩,
    ⟨0, [⟨112,348⟩]⟩, ⟨0, [⟨108,349⟩]⟩,
    ⟨0, [⟨103,350⟩]⟩, ⟨0, [⟨99,351⟩]⟩,
    ⟨0, [⟨94,352⟩]⟩, ⟨0, [⟨90,353⟩]⟩,
    ⟨0, [⟨86,354⟩]⟩, ⟨0, [⟨82,355⟩]⟩,
    ⟨0, [⟨78,355⟩]⟩, ⟨0, [⟨74,356⟩]⟩,
    ⟨0, [⟨70,356⟩]⟩, ⟨0, [⟨66,356⟩]⟩,
    ⟨0, [⟨62,356⟩]⟩, ⟨0, [⟨59,356⟩]⟩,
    ⟨0, [⟨55,356⟩]⟩, ⟨0, [⟨52,356⟩]⟩,
    ⟨0, [⟨48,355⟩]⟩, ⟨0, [⟨45,355⟩]⟩,
    ⟨0, [⟨42,354⟩]⟩, ⟨0, [⟨38,354⟩]⟩,
    ⟨0, [⟨35,353⟩]⟩,
    ⟨0, [⟨32,352⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_128 : Segment quarter 42 128 160 11617 :=
  Segment.checked 128 160 11617 [
    ⟨0, [⟨30,351⟩]⟩, ⟨0, [⟨27,350⟩]⟩,
    ⟨0, [⟨24,349⟩]⟩, ⟨0, [⟨22,347⟩]⟩,
    ⟨0, [⟨19,346⟩]⟩, ⟨0, [⟨17,345⟩]⟩,
    ⟨0, [⟨15,343⟩]⟩, ⟨0, [⟨13,341⟩]⟩,
    ⟨0, [⟨12,339⟩]⟩, ⟨0, [⟨10,338⟩]⟩,
    ⟨0, [⟨9,336⟩]⟩, ⟨0, [⟨9,333⟩]⟩,
    ⟨0, [⟨8,331⟩]⟩, ⟨0, [⟨8,329⟩]⟩,
    ⟨0, [⟨8,327⟩]⟩, ⟨22, [⟨8,324⟩]⟩,
    ⟨45, [⟨8,321⟩]⟩, ⟨59, [⟨8,319⟩]⟩,
    ⟨71, [⟨7,316⟩]⟩, ⟨81, [⟨7,313⟩]⟩,
    ⟨89, [⟨5,310⟩]⟩, ⟨97, [⟨0,306⟩]⟩,
    ⟨103, [⟨0,303⟩]⟩, ⟨109, [⟨0,300⟩]⟩,
    ⟨115, [⟨0,296⟩]⟩, ⟨120, [⟨0,293⟩]⟩,
    ⟨124, [⟨0,289⟩]⟩, ⟨129, [⟨0,285⟩]⟩,
    ⟨132, [⟨0,281⟩]⟩, ⟨136, [⟨0,277⟩]⟩,
    ⟨139, [⟨0,273⟩]⟩,
    ⟨141, [⟨0,268⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_160 : Segment quarter 42 160 192 8172 :=
  Segment.checked 160 192 8172 [
    ⟨143, [⟨0,264⟩]⟩, ⟨145, [⟨0,259⟩]⟩,
    ⟨147, [⟨0,254⟩]⟩, ⟨148, [⟨0,249⟩]⟩,
    ⟨149, [⟨0,244⟩]⟩, ⟨150, [⟨0,239⟩]⟩,
    ⟨150, [⟨0,234⟩]⟩, ⟨150, [⟨0,228⟩]⟩,
    ⟨149, [⟨0,222⟩]⟩, ⟨148, [⟨0,216⟩]⟩,
    ⟨147, [⟨0,210⟩]⟩, ⟨145, [⟨0,204⟩]⟩,
    ⟨142, [⟨0,197⟩]⟩, ⟨140, [⟨0,190⟩]⟩,
    ⟨136, [⟨0,183⟩]⟩, ⟨133, [⟨0,176⟩]⟩,
    ⟨129, [⟨0,168⟩]⟩, ⟨124, [⟨0,160⟩]⟩,
    ⟨119, [⟨0,151⟩]⟩, ⟨113, [⟨0,142⟩]⟩,
    ⟨107, [⟨0,132⟩]⟩, ⟨99, [⟨0,121⟩]⟩,
    ⟨91, [⟨0,110⟩]⟩, ⟨81, [⟨0,96⟩]⟩,
    ⟨70, [⟨0,81⟩]⟩, ⟨55, [⟨0,63⟩]⟩,
    ⟨33, [⟨0,36⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_192 : Segment quarter 42 192 224 0 :=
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
theorem segment042_224 : Segment quarter 42 224 256 0 :=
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
theorem segment042_256 : Segment quarter 42 256 288 0 :=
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
theorem segment042_288 : Segment quarter 42 288 320 4911 :=
  Segment.checked 288 320 4911 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨24, []⟩,
    ⟨40, [⟨0,39⟩]⟩, ⟨50, [⟨0,56⟩]⟩,
    ⟨57, [⟨0,69⟩]⟩, ⟨63, [⟨0,79⟩]⟩,
    ⟨68, [⟨0,88⟩]⟩, ⟨71, [⟨0,97⟩]⟩,
    ⟨74, [⟨0,104⟩]⟩, ⟨76, [⟨0,111⟩]⟩,
    ⟨77, [⟨0,117⟩]⟩, ⟨78, [⟨0,123⟩]⟩,
    ⟨77, [⟨0,129⟩]⟩, ⟨75, [⟨0,134⟩]⟩,
    ⟨73, [⟨4,139⟩]⟩, ⟨70, [⟨8,144⟩]⟩,
    ⟨67, [⟨10,149⟩]⟩, ⟨62, [⟨11,153⟩]⟩,
    ⟨56, [⟨12,157⟩]⟩, ⟨49, [⟨12,161⟩]⟩,
    ⟨39, [⟨12,165⟩]⟩, ⟨25, [⟨12,168⟩]⟩,
    ⟨0, [⟨12,171⟩]⟩, ⟨0, [⟨12,175⟩]⟩,
    ⟨0, [⟨12,177⟩]⟩, ⟨0, [⟨12,180⟩]⟩,
    ⟨0, [⟨13,182⟩]⟩, ⟨0, [⟨14,185⟩]⟩,
    ⟨0, [⟨15,187⟩]⟩,
    ⟨0, [⟨17,189⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_320 : Segment quarter 42 320 352 2654 :=
  Segment.checked 320 352 2654 [
    ⟨0, [⟨19,191⟩]⟩, ⟨0, [⟨22,192⟩]⟩,
    ⟨0, [⟨24,194⟩]⟩, ⟨0, [⟨27,195⟩]⟩,
    ⟨0, [⟨31,196⟩]⟩, ⟨0, [⟨34,197⟩]⟩,
    ⟨0, [⟨38,197⟩]⟩, ⟨0, [⟨42,198⟩]⟩,
    ⟨0, [⟨46,198⟩]⟩, ⟨0, [⟨51,198⟩]⟩,
    ⟨0, [⟨56,197⟩]⟩, ⟨0, [⟨61,197⟩]⟩,
    ⟨0, [⟨66,195⟩]⟩, ⟨0, [⟨72,194⟩]⟩,
    ⟨0, [⟨78,192⟩]⟩, ⟨0, [⟨85,189⟩]⟩,
    ⟨0, [⟨92,186⟩]⟩, ⟨0, [⟨101,182⟩]⟩,
    ⟨0, [⟨110,176⟩]⟩, ⟨0, [⟨123,168⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_352 : Segment quarter 42 352 384 0 :=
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
theorem segment042_384 : Segment quarter 42 384 416 7903 :=
  Segment.checked 384 416 7903 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,63⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨92, [⟨0,105⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨117, [⟨0,135⟩]⟩, ⟨128, [⟨0,147⟩]⟩,
    ⟨138, [⟨0,159⟩]⟩, ⟨147, [⟨0,169⟩]⟩,
    ⟨155, [⟨0,180⟩]⟩, ⟨163, [⟨0,189⟩]⟩,
    ⟨171, [⟨0,198⟩]⟩, ⟨178, [⟨0,207⟩]⟩,
    ⟨184, [⟨0,216⟩]⟩, ⟨190, [⟨0,224⟩]⟩,
    ⟨196, [⟨0,231⟩]⟩, ⟨202, [⟨0,239⟩]⟩,
    ⟨207, [⟨0,246⟩]⟩, ⟨212, [⟨0,253⟩]⟩,
    ⟨216, [⟨0,260⟩]⟩, ⟨221, [⟨0,267⟩]⟩,
    ⟨225, [⟨0,274⟩]⟩,
    ⟨229, [⟨0,280⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_416 : Segment quarter 42 416 448 19609 :=
  Segment.checked 416 448 19609 [
    ⟨232, [⟨0,286⟩]⟩, ⟨236, [⟨0,293⟩]⟩,
    ⟨239, [⟨0,299⟩]⟩, ⟨241, [⟨0,304⟩]⟩,
    ⟨244, [⟨0,310⟩]⟩, ⟨246, [⟨0,316⟩]⟩,
    ⟨248, [⟨0,321⟩]⟩, ⟨250, [⟨0,327⟩]⟩,
    ⟨252, [⟨0,332⟩]⟩, ⟨253, [⟨0,337⟩]⟩,
    ⟨255, [⟨0,343⟩]⟩, ⟨256, [⟨0,348⟩]⟩,
    ⟨256, [⟨0,353⟩]⟩, ⟨257, [⟨0,357⟩]⟩,
    ⟨257, [⟨0,362⟩]⟩, ⟨257, [⟨0,367⟩]⟩,
    ⟨257, [⟨0,372⟩]⟩, ⟨256, [⟨0,376⟩]⟩,
    ⟨255, [⟨0,381⟩]⟩, ⟨254, [⟨0,385⟩]⟩,
    ⟨253, [⟨0,389⟩]⟩, ⟨252, [⟨0,393⟩]⟩,
    ⟨250, [⟨0,397⟩]⟩, ⟨249, [⟨0,402⟩]⟩,
    ⟨247, [⟨0,405⟩]⟩, ⟨245, [⟨0,409⟩]⟩,
    ⟨242, [⟨0,413⟩]⟩, ⟨240, [⟨0,417⟩]⟩,
    ⟨237, [⟨0,421⟩]⟩, ⟨235, [⟨0,424⟩]⟩,
    ⟨232, [⟨0,428⟩]⟩,
    ⟨228, [⟨0,431⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_448 : Segment quarter 42 448 480 19810 :=
  Segment.checked 448 480 19810 [
    ⟨225, [⟨0,434⟩]⟩, ⟨222, [⟨0,438⟩]⟩,
    ⟨218, [⟨0,441⟩]⟩, ⟨214, [⟨0,444⟩]⟩,
    ⟨210, [⟨0,447⟩]⟩, ⟨206, [⟨0,450⟩]⟩,
    ⟨202, [⟨0,453⟩]⟩, ⟨197, [⟨0,456⟩]⟩,
    ⟨193, [⟨0,458⟩]⟩, ⟨188, [⟨0,461⟩]⟩,
    ⟨183, [⟨0,464⟩]⟩, ⟨178, [⟨0,466⟩]⟩,
    ⟨173, [⟨0,469⟩]⟩, ⟨167, [⟨0,471⟩]⟩,
    ⟨162, [⟨0,473⟩]⟩, ⟨156, [⟨0,475⟩]⟩,
    ⟨151, [⟨0,478⟩]⟩, ⟨145, [⟨0,480⟩]⟩,
    ⟨139, [⟨0,482⟩]⟩, ⟨133, [⟨0,484⟩]⟩,
    ⟨127, [⟨0,485⟩]⟩, ⟨120, [⟨0,487⟩]⟩,
    ⟨114, [⟨0,489⟩]⟩, ⟨107, [⟨0,490⟩]⟩,
    ⟨101, [⟨0,492⟩]⟩, ⟨94, [⟨0,493⟩]⟩,
    ⟨87, [⟨0,495⟩]⟩, ⟨79, [⟨3,496⟩]⟩,
    ⟨72, [⟨12,497⟩]⟩, ⟨64, [⟨15,498⟩]⟩,
    ⟨56, [⟨17,499⟩]⟩,
    ⟨48, [⟨19,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment042_480 : Segment quarter 42 480 512 16549 :=
  Segment.checked 480 512 16549 [
    ⟨38, [⟨20,501⟩]⟩, ⟨28, [⟨20,502⟩]⟩,
    ⟨12, [⟨21,503⟩]⟩, ⟨0, [⟨21,503⟩]⟩,
    ⟨0, [⟨22,504⟩]⟩, ⟨0, [⟨23,504⟩]⟩,
    ⟨0, [⟨25,505⟩]⟩, ⟨0, [⟨27,505⟩]⟩,
    ⟨0, [⟨29,505⟩]⟩, ⟨0, [⟨32,505⟩]⟩,
    ⟨0, [⟨35,505⟩]⟩, ⟨0, [⟨38,505⟩]⟩,
    ⟨0, [⟨42,505⟩]⟩, ⟨0, [⟨47,505⟩]⟩,
    ⟨0, [⟨51,505⟩]⟩, ⟨0, [⟨56,504⟩]⟩,
    ⟨20, [⟨60,504⟩]⟩, ⟨33, [⟨65,503⟩]⟩,
    ⟨43, [⟨0,6⟩, ⟨69,503⟩]⟩, ⟨52, [⟨0,24⟩, ⟨73,502⟩]⟩,
    ⟨60, [⟨0,34⟩, ⟨77,501⟩]⟩, ⟨68, [⟨0,42⟩, ⟨80,500⟩]⟩,
    ⟨76, [⟨0,50⟩, ⟨83,499⟩]⟩, ⟨84, [⟨0,57⟩, ⟨84,498⟩]⟩,
    ⟨91, [⟨0,66⟩, ⟨84,497⟩]⟩, ⟨98, [⟨0,78⟩, ⟨78,84⟩, ⟨84,96⟩, ⟨96,496⟩]⟩,
    ⟨105, [⟨0,72⟩, ⟨72,96⟩, ⟨96,495⟩]⟩, ⟨112, [⟨0,48⟩, ⟨48,96⟩, ⟨96,494⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩, ⟨126, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,144⟩, ⟨144,489⟩]⟩,
    ⟨139, [⟨0,96⟩, ⟨96,144⟩, ⟨144,488⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row042 : Segment quarter 42 0 512 147624 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment042_000 segment042_032) (Segment.join segment042_064 segment042_096)) (Segment.join (Segment.join segment042_128 segment042_160) (Segment.join segment042_192 segment042_224))) (Segment.join (Segment.join (Segment.join segment042_256 segment042_288) (Segment.join segment042_320 segment042_352)) (Segment.join (Segment.join segment042_384 segment042_416) (Segment.join segment042_448 segment042_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_000 : Segment quarter 43 0 32 21496 :=
  Segment.checked 0 32 21496 [
    ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,485⟩]⟩, ⟨154, [⟨0,144⟩, ⟨144,483⟩]⟩,
    ⟨161, [⟨0,144⟩, ⟨144,481⟩]⟩, ⟨167, [⟨0,144⟩, ⟨144,480⟩]⟩,
    ⟨172, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩, ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩,
    ⟨184, [⟨0,96⟩, ⟨96,192⟩, ⟨192,473⟩]⟩, ⟨189, [⟨0,96⟩, ⟨96,192⟩, ⟨192,471⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨205, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,417⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,400⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_032 : Segment quarter 43 32 64 19095 :=
  Segment.checked 32 64 19095 [
    ⟨279, [⟨0,192⟩, ⟨192,396⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,392⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,388⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,384⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,380⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,368⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,364⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,360⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,346⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,337⟩]⟩, ⟨279, [⟨0,312⟩, ⟨312,333⟩]⟩,
    ⟨277, [⟨0,312⟩, ⟨312,328⟩]⟩, ⟨275, [⟨0,318⟩, ⟨318,323⟩]⟩,
    ⟨273, [⟨0,312⟩, ⟨312,318⟩]⟩, ⟨271, [⟨0,314⟩]⟩,
    ⟨268, [⟨0,309⟩]⟩, ⟨265, [⟨0,304⟩]⟩,
    ⟨262, [⟨0,298⟩]⟩, ⟨259, [⟨0,293⟩]⟩,
    ⟨256, [⟨0,288⟩]⟩, ⟨252, [⟨0,283⟩]⟩,
    ⟨249, [⟨0,277⟩]⟩, ⟨245, [⟨0,272⟩]⟩,
    ⟨240, [⟨0,266⟩]⟩, ⟨236, [⟨0,260⟩]⟩,
    ⟨231, [⟨0,255⟩]⟩,
    ⟨226, [⟨0,249⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_064 : Segment quarter 43 64 96 7452 :=
  Segment.checked 64 96 7452 [
    ⟨221, [⟨0,243⟩]⟩, ⟨216, [⟨0,236⟩]⟩,
    ⟨210, [⟨0,230⟩]⟩, ⟨204, [⟨0,223⟩]⟩,
    ⟨198, [⟨0,217⟩]⟩, ⟨192, [⟨0,210⟩]⟩,
    ⟨185, [⟨0,203⟩]⟩, ⟨178, [⟨0,195⟩]⟩,
    ⟨171, [⟨0,187⟩]⟩, ⟨163, [⟨0,179⟩]⟩,
    ⟨155, [⟨0,171⟩]⟩, ⟨147, [⟨0,162⟩]⟩,
    ⟨138, [⟨0,152⟩]⟩, ⟨128, [⟨0,142⟩]⟩,
    ⟨118, [⟨0,131⟩]⟩, ⟨107, [⟨0,119⟩]⟩,
    ⟨95, [⟨0,106⟩]⟩, ⟨81, [⟨0,91⟩]⟩,
    ⟨64, [⟨0,72⟩]⟩, ⟨42, [⟨0,47⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨233,278⟩]⟩, ⟨0, [⟨221,288⟩]⟩,
    ⟨0, [⟨212,296⟩]⟩, ⟨0, [⟨203,302⟩]⟩,
    ⟨0, [⟨196,307⟩]⟩, ⟨0, [⟨189,312⟩]⟩,
    ⟨0, [⟨182,316⟩]⟩, ⟨0, [⟨176,320⟩]⟩,
    ⟨0, [⟨170,323⟩]⟩,
    ⟨0, [⟨164,327⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_096 : Segment quarter 43 96 128 8396 :=
  Segment.checked 96 128 8396 [
    ⟨0, [⟨159,330⟩]⟩, ⟨0, [⟨153,332⟩]⟩,
    ⟨0, [⟨148,335⟩]⟩, ⟨0, [⟨143,337⟩]⟩,
    ⟨0, [⟨138,340⟩]⟩, ⟨0, [⟨133,342⟩]⟩,
    ⟨0, [⟨128,344⟩]⟩, ⟨0, [⟨123,346⟩]⟩,
    ⟨0, [⟨118,347⟩]⟩, ⟨0, [⟨113,349⟩]⟩,
    ⟨0, [⟨109,350⟩]⟩, ⟨0, [⟨104,351⟩]⟩,
    ⟨0, [⟨100,353⟩]⟩, ⟨0, [⟨96,354⟩]⟩,
    ⟨0, [⟨91,354⟩]⟩, ⟨0, [⟨87,355⟩]⟩,
    ⟨0, [⟨83,356⟩]⟩, ⟨0, [⟨79,357⟩]⟩,
    ⟨0, [⟨75,357⟩]⟩, ⟨0, [⟨71,357⟩]⟩,
    ⟨0, [⟨67,358⟩]⟩, ⟨0, [⟨63,358⟩]⟩,
    ⟨0, [⟨60,358⟩]⟩, ⟨0, [⟨56,358⟩]⟩,
    ⟨0, [⟨53,357⟩]⟩, ⟨0, [⟨49,357⟩]⟩,
    ⟨0, [⟨46,357⟩]⟩, ⟨0, [⟨43,356⟩]⟩,
    ⟨0, [⟨39,355⟩]⟩, ⟨0, [⟨36,355⟩]⟩,
    ⟨0, [⟨33,354⟩]⟩,
    ⟨0, [⟨30,353⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_128 : Segment quarter 43 128 160 11713 :=
  Segment.checked 128 160 11713 [
    ⟨0, [⟨28,352⟩]⟩, ⟨0, [⟨25,351⟩]⟩,
    ⟨0, [⟨23,349⟩]⟩, ⟨0, [⟨20,348⟩]⟩,
    ⟨0, [⟨18,347⟩]⟩, ⟨0, [⟨16,345⟩]⟩,
    ⟨0, [⟨14,343⟩]⟩, ⟨0, [⟨12,342⟩]⟩,
    ⟨0, [⟨11,340⟩]⟩, ⟨0, [⟨10,338⟩]⟩,
    ⟨0, [⟨9,336⟩]⟩, ⟨0, [⟨8,334⟩]⟩,
    ⟨0, [⟨8,331⟩]⟩, ⟨0, [⟨8,329⟩]⟩,
    ⟨0, [⟨8,326⟩]⟩, ⟨39, [⟨8,324⟩]⟩,
    ⟨55, [⟨8,321⟩]⟩, ⟨67, [⟨7,318⟩]⟩,
    ⟨78, [⟨7,315⟩]⟩, ⟨87, [⟨6,312⟩]⟩,
    ⟨94, [⟨3,309⟩]⟩, ⟨101, [⟨0,306⟩]⟩,
    ⟨108, [⟨0,303⟩]⟩, ⟨113, [⟨0,299⟩]⟩,
    ⟨118, [⟨0,296⟩]⟩, ⟨123, [⟨0,292⟩]⟩,
    ⟨127, [⟨0,288⟩]⟩, ⟨131, [⟨0,284⟩]⟩,
    ⟨135, [⟨0,280⟩]⟩, ⟨138, [⟨0,276⟩]⟩,
    ⟨141, [⟨0,271⟩]⟩,
    ⟨143, [⟨0,267⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_160 : Segment quarter 43 160 192 8036 :=
  Segment.checked 160 192 8036 [
    ⟨145, [⟨0,262⟩]⟩, ⟨147, [⟨0,258⟩]⟩,
    ⟨148, [⟨0,253⟩]⟩, ⟨150, [⟨0,248⟩]⟩,
    ⟨150, [⟨0,243⟩]⟩, ⟨151, [⟨0,237⟩]⟩,
    ⟨151, [⟨0,232⟩]⟩, ⟨150, [⟨0,226⟩]⟩,
    ⟨149, [⟨0,220⟩]⟩, ⟨148, [⟨0,214⟩]⟩,
    ⟨146, [⟨0,208⟩]⟩, ⟨144, [⟨0,202⟩]⟩,
    ⟨142, [⟨0,195⟩]⟩, ⟨139, [⟨0,188⟩]⟩,
    ⟨136, [⟨0,181⟩]⟩, ⟨132, [⟨0,173⟩]⟩,
    ⟨127, [⟨0,165⟩]⟩, ⟨123, [⟨0,157⟩]⟩,
    ⟨117, [⟨0,148⟩]⟩, ⟨111, [⟨0,138⟩]⟩,
    ⟨104, [⟨0,128⟩]⟩, ⟨97, [⟨0,117⟩]⟩,
    ⟨88, [⟨0,105⟩]⟩, ⟨77, [⟨0,91⟩]⟩,
    ⟨64, [⟨0,75⟩]⟩, ⟨48, [⟨0,54⟩]⟩,
    ⟨19, [⟨0,15⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_192 : Segment quarter 43 192 224 0 :=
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
theorem segment043_224 : Segment quarter 43 224 256 0 :=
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
theorem segment043_256 : Segment quarter 43 256 288 0 :=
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
theorem segment043_288 : Segment quarter 43 288 320 4912 :=
  Segment.checked 288 320 4912 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨31, [⟨0,22⟩]⟩,
    ⟨44, [⟨0,46⟩]⟩, ⟨52, [⟨0,61⟩]⟩,
    ⟨59, [⟨0,73⟩]⟩, ⟨65, [⟨0,82⟩]⟩,
    ⟨69, [⟨0,91⟩]⟩, ⟨72, [⟨0,99⟩]⟩,
    ⟨75, [⟨0,106⟩]⟩, ⟨76, [⟨0,113⟩]⟩,
    ⟨77, [⟨0,119⟩]⟩, ⟨76, [⟨0,125⟩]⟩,
    ⟨75, [⟨0,130⟩]⟩, ⟨73, [⟨1,136⟩]⟩,
    ⟨71, [⟨8,140⟩]⟩, ⟨67, [⟨10,145⟩]⟩,
    ⟨63, [⟨11,150⟩]⟩, ⟨58, [⟨12,154⟩]⟩,
    ⟨51, [⟨12,158⟩]⟩, ⟨42, [⟨12,161⟩]⟩,
    ⟨30, [⟨12,165⟩]⟩, ⟨0, [⟨12,168⟩]⟩,
    ⟨0, [⟨12,172⟩]⟩, ⟨0, [⟨12,174⟩]⟩,
    ⟨0, [⟨12,177⟩]⟩, ⟨0, [⟨13,180⟩]⟩,
    ⟨0, [⟨13,182⟩]⟩, ⟨0, [⟨15,184⟩]⟩,
    ⟨0, [⟨16,186⟩]⟩,
    ⟨0, [⟨18,188⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_320 : Segment quarter 43 320 352 2462 :=
  Segment.checked 320 352 2462 [
    ⟨0, [⟨21,190⟩]⟩, ⟨0, [⟨24,191⟩]⟩,
    ⟨0, [⟨27,192⟩]⟩, ⟨0, [⟨30,194⟩]⟩,
    ⟨0, [⟨33,194⟩]⟩, ⟨0, [⟨37,195⟩]⟩,
    ⟨0, [⟨41,196⟩]⟩, ⟨0, [⟨45,196⟩]⟩,
    ⟨0, [⟨50,196⟩]⟩, ⟨0, [⟨54,195⟩]⟩,
    ⟨0, [⟨60,195⟩]⟩, ⟨0, [⟨65,193⟩]⟩,
    ⟨0, [⟨71,192⟩]⟩, ⟨0, [⟨77,190⟩]⟩,
    ⟨0, [⟨84,187⟩]⟩, ⟨0, [⟨91,184⟩]⟩,
    ⟨0, [⟨99,180⟩]⟩, ⟨0, [⟨109,175⟩]⟩,
    ⟨0, [⟨121,166⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_352 : Segment quarter 43 352 384 0 :=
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
theorem segment043_384 : Segment quarter 43 384 416 8108 :=
  Segment.checked 384 416 8108 [
    ⟨0, []⟩, ⟨0, []⟩,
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
    ⟨187, [⟨0,219⟩]⟩, ⟨193, [⟨0,227⟩]⟩,
    ⟨198, [⟨0,235⟩]⟩, ⟨204, [⟨0,242⟩]⟩,
    ⟨209, [⟨0,249⟩]⟩, ⟨214, [⟨0,256⟩]⟩,
    ⟨218, [⟨0,263⟩]⟩, ⟨222, [⟨0,270⟩]⟩,
    ⟨226, [⟨0,276⟩]⟩,
    ⟨230, [⟨0,283⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_416 : Segment quarter 43 416 448 19659 :=
  Segment.checked 416 448 19659 [
    ⟨233, [⟨0,289⟩]⟩, ⟨237, [⟨0,295⟩]⟩,
    ⟨240, [⟨0,301⟩]⟩, ⟨242, [⟨0,307⟩]⟩,
    ⟨245, [⟨0,313⟩]⟩, ⟨247, [⟨0,318⟩]⟩,
    ⟨249, [⟨0,324⟩]⟩, ⟨251, [⟨0,329⟩]⟩,
    ⟨252, [⟨0,334⟩]⟩, ⟨254, [⟨0,340⟩]⟩,
    ⟨255, [⟨0,345⟩]⟩, ⟨256, [⟨0,350⟩]⟩,
    ⟨256, [⟨0,355⟩]⟩, ⟨257, [⟨0,360⟩]⟩,
    ⟨257, [⟨0,364⟩]⟩, ⟨256, [⟨0,369⟩]⟩,
    ⟨256, [⟨0,373⟩]⟩, ⟨255, [⟨0,378⟩]⟩,
    ⟨255, [⟨0,382⟩]⟩, ⟨254, [⟨0,387⟩]⟩,
    ⟨252, [⟨0,391⟩]⟩, ⟨251, [⟨0,395⟩]⟩,
    ⟨249, [⟨0,399⟩]⟩, ⟨247, [⟨0,403⟩]⟩,
    ⟨245, [⟨0,407⟩]⟩, ⟨243, [⟨0,411⟩]⟩,
    ⟨241, [⟨0,415⟩]⟩, ⟨238, [⟨0,418⟩]⟩,
    ⟨236, [⟨0,422⟩]⟩, ⟨233, [⟨0,426⟩]⟩,
    ⟨230, [⟨0,429⟩]⟩,
    ⟨226, [⟨0,432⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_448 : Segment quarter 43 448 480 19705 :=
  Segment.checked 448 480 19705 [
    ⟨223, [⟨0,436⟩]⟩, ⟨219, [⟨0,439⟩]⟩,
    ⟨216, [⟨0,442⟩]⟩, ⟨212, [⟨0,445⟩]⟩,
    ⟨208, [⟨0,448⟩]⟩, ⟨203, [⟨0,451⟩]⟩,
    ⟨199, [⟨0,454⟩]⟩, ⟨194, [⟨0,457⟩]⟩,
    ⟨190, [⟨0,460⟩]⟩, ⟨185, [⟨0,462⟩]⟩,
    ⟨180, [⟨0,465⟩]⟩, ⟨175, [⟨0,467⟩]⟩,
    ⟨170, [⟨0,470⟩]⟩, ⟨164, [⟨0,472⟩]⟩,
    ⟨159, [⟨0,474⟩]⟩, ⟨153, [⟨0,476⟩]⟩,
    ⟨147, [⟨0,478⟩]⟩, ⟨141, [⟨0,480⟩]⟩,
    ⟨135, [⟨0,482⟩]⟩, ⟨129, [⟨0,484⟩]⟩,
    ⟨123, [⟨0,486⟩]⟩, ⟨117, [⟨0,488⟩]⟩,
    ⟨110, [⟨0,489⟩]⟩, ⟨103, [⟨0,491⟩]⟩,
    ⟨96, [⟨0,492⟩]⟩, ⟨89, [⟨0,494⟩]⟩,
    ⟨82, [⟨0,495⟩]⟩, ⟨75, [⟨10,496⟩]⟩,
    ⟨67, [⟨14,497⟩]⟩, ⟨59, [⟨17,498⟩]⟩,
    ⟨51, [⟨18,499⟩]⟩,
    ⟨42, [⟨19,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment043_480 : Segment quarter 43 480 512 16581 :=
  Segment.checked 480 512 16581 [
    ⟨32, [⟨20,501⟩]⟩, ⟨19, [⟨20,502⟩]⟩,
    ⟨0, [⟨21,503⟩]⟩, ⟨0, [⟨22,503⟩]⟩,
    ⟨0, [⟨23,504⟩]⟩, ⟨0, [⟨24,504⟩]⟩,
    ⟨0, [⟨25,505⟩]⟩, ⟨0, [⟨28,505⟩]⟩,
    ⟨0, [⟨30,505⟩]⟩, ⟨0, [⟨33,505⟩]⟩,
    ⟨0, [⟨36,505⟩]⟩, ⟨0, [⟨40,505⟩]⟩,
    ⟨0, [⟨44,505⟩]⟩, ⟨0, [⟨49,505⟩]⟩,
    ⟨0, [⟨53,504⟩]⟩, ⟨8, [⟨58,504⟩]⟩,
    ⟨26, [⟨63,503⟩]⟩, ⟨37, [⟨67,503⟩]⟩,
    ⟨47, [⟨0,17⟩, ⟨72,502⟩]⟩, ⟨56, [⟨0,29⟩, ⟨76,501⟩]⟩,
    ⟨64, [⟨0,38⟩, ⟨79,501⟩]⟩, ⟨72, [⟨0,46⟩, ⟨82,500⟩]⟩,
    ⟨80, [⟨0,54⟩, ⟨84,499⟩]⟩, ⟨87, [⟨0,61⟩, ⟨84,498⟩]⟩,
    ⟨94, [⟨0,70⟩, ⟨84,496⟩, ⟨496,497⟩]⟩, ⟨102, [⟨0,72⟩, ⟨72,84⟩, ⟨84,96⟩, ⟨96,495⟩]⟩,
    ⟨109, [⟨0,72⟩, ⟨72,96⟩, ⟨96,494⟩]⟩, ⟨115, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩, ⟨129, [⟨0,96⟩, ⟨96,144⟩, ⟨144,490⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,144⟩, ⟨144,488⟩]⟩,
    ⟨142, [⟨0,96⟩, ⟨96,144⟩, ⟨144,487⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row043 : Segment quarter 43 0 512 147615 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment043_000 segment043_032) (Segment.join segment043_064 segment043_096)) (Segment.join (Segment.join segment043_128 segment043_160) (Segment.join segment043_192 segment043_224))) (Segment.join (Segment.join (Segment.join segment043_256 segment043_288) (Segment.join segment043_320 segment043_352)) (Segment.join (Segment.join segment043_384 segment043_416) (Segment.join segment043_448 segment043_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_000 : Segment quarter 44 0 32 21511 :=
  Segment.checked 0 32 21511 [
    ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,484⟩]⟩, ⟨158, [⟨0,144⟩, ⟨144,482⟩]⟩,
    ⟨164, [⟨0,144⟩, ⟨144,480⟩]⟩, ⟨170, [⟨0,144⟩, ⟨144,478⟩]⟩,
    ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩, ⟨181, [⟨0,96⟩, ⟨96,192⟩, ⟨192,474⟩]⟩,
    ⟨187, [⟨0,96⟩, ⟨96,192⟩, ⟨192,472⟩]⟩, ⟨192, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨197, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨203, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨208, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨213, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨222, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨231, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨235, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨239, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,415⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,397⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_032 : Segment quarter 44 32 64 19001 :=
  Segment.checked 32 64 19001 [
    ⟨280, [⟨0,192⟩, ⟨192,394⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨283, [⟨0,192⟩, ⟨192,386⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,382⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,370⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,366⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,357⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,353⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,348⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,344⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,339⟩]⟩,
    ⟨280, [⟨0,312⟩, ⟨312,335⟩]⟩, ⟨278, [⟨0,312⟩, ⟨312,330⟩]⟩,
    ⟨277, [⟨0,312⟩, ⟨312,326⟩]⟩, ⟨274, [⟨0,312⟩, ⟨312,321⟩]⟩,
    ⟨272, [⟨0,316⟩]⟩, ⟨270, [⟨0,311⟩]⟩,
    ⟨267, [⟨0,306⟩]⟩, ⟨264, [⟨0,301⟩]⟩,
    ⟨261, [⟨0,296⟩]⟩, ⟨258, [⟨0,291⟩]⟩,
    ⟨255, [⟨0,285⟩]⟩, ⟨251, [⟨0,280⟩]⟩,
    ⟨247, [⟨0,275⟩]⟩, ⟨243, [⟨0,269⟩]⟩,
    ⟨239, [⟨0,263⟩]⟩, ⟨234, [⟨0,258⟩]⟩,
    ⟨229, [⟨0,252⟩]⟩,
    ⟨224, [⟨0,246⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_064 : Segment quarter 44 64 96 7445 :=
  Segment.checked 64 96 7445 [
    ⟨219, [⟨0,240⟩]⟩, ⟨214, [⟨0,233⟩]⟩,
    ⟨208, [⟨0,227⟩]⟩, ⟨202, [⟨0,220⟩]⟩,
    ⟨196, [⟨0,214⟩]⟩, ⟨189, [⟨0,207⟩]⟩,
    ⟨182, [⟨0,199⟩]⟩, ⟨175, [⟨0,192⟩]⟩,
    ⟨168, [⟨0,184⟩]⟩, ⟨160, [⟨0,176⟩]⟩,
    ⟨152, [⟨0,167⟩]⟩, ⟨143, [⟨0,158⟩]⟩,
    ⟨134, [⟨0,148⟩]⟩, ⟨124, [⟨0,138⟩]⟩,
    ⟨114, [⟨0,127⟩]⟩, ⟨102, [⟨0,114⟩]⟩,
    ⟨89, [⟨0,100⟩]⟩, ⟨75, [⟨0,84⟩]⟩,
    ⟨56, [⟨0,63⟩]⟩, ⟨29, [⟨0,31⟩]⟩,
    ⟨0, []⟩, ⟨0, [⟨234,279⟩]⟩,
    ⟨0, [⟨222,289⟩]⟩, ⟨0, [⟨213,297⟩]⟩,
    ⟨0, [⟨204,303⟩]⟩, ⟨0, [⟨197,308⟩]⟩,
    ⟨0, [⟨190,313⟩]⟩, ⟨0, [⟨184,317⟩]⟩,
    ⟨0, [⟨177,321⟩]⟩, ⟨0, [⟨171,324⟩]⟩,
    ⟨0, [⟨166,328⟩]⟩,
    ⟨0, [⟨160,331⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_096 : Segment quarter 44 96 128 8556 :=
  Segment.checked 96 128 8556 [
    ⟨0, [⟨154,333⟩]⟩, ⟨0, [⟨149,336⟩]⟩,
    ⟨0, [⟨144,338⟩]⟩, ⟨0, [⟨139,341⟩]⟩,
    ⟨0, [⟨134,343⟩]⟩, ⟨0, [⟨129,345⟩]⟩,
    ⟨0, [⟨124,347⟩]⟩, ⟨0, [⟨119,348⟩]⟩,
    ⟨0, [⟨115,350⟩]⟩, ⟨0, [⟨110,351⟩]⟩,
    ⟨0, [⟨106,353⟩]⟩, ⟨0, [⟨101,354⟩]⟩,
    ⟨0, [⟨97,355⟩]⟩, ⟨0, [⟨93,356⟩]⟩,
    ⟨0, [⟨88,357⟩]⟩, ⟨0, [⟨84,357⟩]⟩,
    ⟨0, [⟨80,358⟩]⟩, ⟨0, [⟨76,358⟩]⟩,
    ⟨0, [⟨72,359⟩]⟩, ⟨0, [⟨68,359⟩]⟩,
    ⟨0, [⟨65,359⟩]⟩, ⟨0, [⟨61,359⟩]⟩,
    ⟨0, [⟨57,359⟩]⟩, ⟨0, [⟨54,359⟩]⟩,
    ⟨0, [⟨50,359⟩]⟩, ⟨0, [⟨47,358⟩]⟩,
    ⟨0, [⟨44,358⟩]⟩, ⟨0, [⟨40,357⟩]⟩,
    ⟨0, [⟨37,356⟩]⟩, ⟨0, [⟨34,356⟩]⟩,
    ⟨0, [⟨31,355⟩]⟩,
    ⟨0, [⟨29,354⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_128 : Segment quarter 44 128 160 11836 :=
  Segment.checked 128 160 11836 [
    ⟨0, [⟨26,353⟩]⟩, ⟨0, [⟨23,351⟩]⟩,
    ⟨0, [⟨21,350⟩]⟩, ⟨0, [⟨19,349⟩]⟩,
    ⟨0, [⟨16,347⟩]⟩, ⟨0, [⟨15,345⟩]⟩,
    ⟨0, [⟨13,344⟩]⟩, ⟨0, [⟨11,342⟩]⟩,
    ⟨0, [⟨10,340⟩]⟩, ⟨0, [⟨9,338⟩]⟩,
    ⟨0, [⟨8,336⟩]⟩, ⟨0, [⟨8,334⟩]⟩,
    ⟨0, [⟨8,331⟩]⟩, ⟨0, [⟨8,329⟩]⟩,
    ⟨31, [⟨8,326⟩]⟩, ⟨50, [⟨8,324⟩]⟩,
    ⟨64, [⟨8,321⟩]⟩, ⟨75, [⟨7,318⟩]⟩,
    ⟨84, [⟨6,315⟩]⟩, ⟨92, [⟨4,312⟩]⟩,
    ⟨99, [⟨0,309⟩]⟩, ⟨106, [⟨0,305⟩]⟩,
    ⟨112, [⟨0,302⟩]⟩, ⟨117, [⟨0,298⟩]⟩,
    ⟨122, [⟨0,295⟩]⟩, ⟨126, [⟨0,291⟩]⟩,
    ⟨130, [⟨0,287⟩]⟩, ⟨134, [⟨0,283⟩]⟩,
    ⟨137, [⟨0,279⟩]⟩, ⟨140, [⟨0,275⟩]⟩,
    ⟨143, [⟨0,270⟩]⟩,
    ⟨145, [⟨0,266⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_160 : Segment quarter 44 160 192 7885 :=
  Segment.checked 160 192 7885 [
    ⟨147, [⟨0,261⟩]⟩, ⟨149, [⟨0,256⟩]⟩,
    ⟨150, [⟨0,251⟩]⟩, ⟨151, [⟨0,246⟩]⟩,
    ⟨151, [⟨0,241⟩]⟩, ⟨152, [⟨0,236⟩]⟩,
    ⟨151, [⟨0,230⟩]⟩, ⟨151, [⟨0,224⟩]⟩,
    ⟨150, [⟨0,219⟩]⟩, ⟨148, [⟨0,212⟩]⟩,
    ⟨146, [⟨0,206⟩]⟩, ⟨144, [⟨0,199⟩]⟩,
    ⟨141, [⟨0,193⟩]⟩, ⟨138, [⟨0,185⟩]⟩,
    ⟨135, [⟨0,178⟩]⟩, ⟨131, [⟨0,170⟩]⟩,
    ⟨126, [⟨0,162⟩]⟩, ⟨121, [⟨0,153⟩]⟩,
    ⟨115, [⟨0,144⟩]⟩, ⟨109, [⟨0,134⟩]⟩,
    ⟨102, [⟨0,124⟩]⟩, ⟨93, [⟨0,112⟩]⟩,
    ⟨84, [⟨0,100⟩]⟩, ⟨72, [⟨0,85⟩]⟩,
    ⟨58, [⟨0,67⟩]⟩, ⟨39, [⟨0,43⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_192 : Segment quarter 44 192 224 0 :=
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
theorem segment044_224 : Segment quarter 44 224 256 0 :=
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
theorem segment044_256 : Segment quarter 44 256 288 0 :=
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
theorem segment044_288 : Segment quarter 44 288 320 4927 :=
  Segment.checked 288 320 4927 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨19, []⟩, ⟨37, [⟨0,33⟩]⟩,
    ⟨47, [⟨0,52⟩]⟩, ⟨55, [⟨0,65⟩]⟩,
    ⟨61, [⟨0,76⟩]⟩, ⟨66, [⟨0,85⟩]⟩,
    ⟨70, [⟨0,94⟩]⟩, ⟨72, [⟨0,101⟩]⟩,
    ⟨75, [⟨0,108⟩]⟩, ⟨76, [⟨0,115⟩]⟩,
    ⟨76, [⟨0,121⟩]⟩, ⟨75, [⟨0,126⟩]⟩,
    ⟨73, [⟨0,132⟩]⟩, ⟨71, [⟨7,137⟩]⟩,
    ⟨68, [⟨9,141⟩]⟩, ⟨64, [⟨11,146⟩]⟩,
    ⟨59, [⟨12,150⟩]⟩, ⟨53, [⟨12,154⟩]⟩,
    ⟨45, [⟨12,158⟩]⟩, ⟨35, [⟨12,162⟩]⟩,
    ⟨17, [⟨12,165⟩]⟩, ⟨0, [⟨12,168⟩]⟩,
    ⟨0, [⟨12,172⟩]⟩, ⟨0, [⟨12,174⟩]⟩,
    ⟨0, [⟨12,177⟩]⟩, ⟨0, [⟨13,179⟩]⟩,
    ⟨0, [⟨14,182⟩]⟩, ⟨0, [⟨16,184⟩]⟩,
    ⟨0, [⟨18,185⟩]⟩,
    ⟨0, [⟨20,187⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_320 : Segment quarter 44 320 352 2278 :=
  Segment.checked 320 352 2278 [
    ⟨0, [⟨23,189⟩]⟩, ⟨0, [⟨26,190⟩]⟩,
    ⟨0, [⟨29,191⟩]⟩, ⟨0, [⟨32,192⟩]⟩,
    ⟨0, [⟨36,193⟩]⟩, ⟨0, [⟨40,193⟩]⟩,
    ⟨0, [⟨44,194⟩]⟩, ⟨0, [⟨49,194⟩]⟩,
    ⟨0, [⟨53,193⟩]⟩, ⟨0, [⟨58,192⟩]⟩,
    ⟨0, [⟨64,191⟩]⟩, ⟨0, [⟨69,190⟩]⟩,
    ⟨0, [⟨76,188⟩]⟩, ⟨0, [⟨82,186⟩]⟩,
    ⟨0, [⟨90,182⟩]⟩, ⟨0, [⟨98,178⟩]⟩,
    ⟨0, [⟨107,173⟩]⟩, ⟨0, [⟨120,165⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_352 : Segment quarter 44 352 384 0 :=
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
theorem segment044_384 : Segment quarter 44 384 416 8293 :=
  Segment.checked 384 416 8293 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨103, [⟨0,118⟩]⟩, ⟨115, [⟨0,132⟩]⟩,
    ⟨126, [⟨0,145⟩]⟩, ⟨136, [⟨0,157⟩]⟩,
    ⟨145, [⟨0,167⟩]⟩, ⟨154, [⟨0,178⟩]⟩,
    ⟨162, [⟨0,187⟩]⟩, ⟨169, [⟨0,197⟩]⟩,
    ⟨176, [⟨0,206⟩]⟩, ⟨183, [⟨0,214⟩]⟩,
    ⟨189, [⟨0,222⟩]⟩, ⟨195, [⟨0,230⟩]⟩,
    ⟨200, [⟨0,238⟩]⟩, ⟨206, [⟨0,245⟩]⟩,
    ⟨211, [⟨0,252⟩]⟩, ⟨215, [⟨0,259⟩]⟩,
    ⟨220, [⟨0,266⟩]⟩, ⟨224, [⟨0,273⟩]⟩,
    ⟨228, [⟨0,279⟩]⟩,
    ⟨231, [⟨0,285⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_416 : Segment quarter 44 416 448 19705 :=
  Segment.checked 416 448 19705 [
    ⟨234, [⟨0,292⟩]⟩, ⟨238, [⟨0,298⟩]⟩,
    ⟨240, [⟨0,304⟩]⟩, ⟨243, [⟨0,309⟩]⟩,
    ⟨245, [⟨0,315⟩]⟩, ⟨248, [⟨0,321⟩]⟩,
    ⟨249, [⟨0,326⟩]⟩, ⟨251, [⟨0,331⟩]⟩,
    ⟨253, [⟨0,337⟩]⟩, ⟨254, [⟨0,342⟩]⟩,
    ⟨255, [⟨0,347⟩]⟩, ⟨255, [⟨0,352⟩]⟩,
    ⟨256, [⟨0,357⟩]⟩, ⟨256, [⟨0,362⟩]⟩,
    ⟨256, [⟨0,366⟩]⟩, ⟨256, [⟨0,371⟩]⟩,
    ⟨255, [⟨0,375⟩]⟩, ⟨255, [⟨0,380⟩]⟩,
    ⟨254, [⟨0,384⟩]⟩, ⟨252, [⟨0,388⟩]⟩,
    ⟨251, [⟨0,393⟩]⟩, ⟨250, [⟨0,397⟩]⟩,
    ⟨248, [⟨0,401⟩]⟩, ⟨246, [⟨0,405⟩]⟩,
    ⟨244, [⟨0,409⟩]⟩, ⟨242, [⟨0,413⟩]⟩,
    ⟨239, [⟨0,416⟩]⟩, ⟨237, [⟨0,420⟩]⟩,
    ⟨234, [⟨0,424⟩]⟩, ⟨231, [⟨0,427⟩]⟩,
    ⟨228, [⟨0,430⟩]⟩,
    ⟨224, [⟨0,434⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_448 : Segment quarter 44 448 480 19608 :=
  Segment.checked 448 480 19608 [
    ⟨221, [⟨0,437⟩]⟩, ⟨217, [⟨0,440⟩]⟩,
    ⟨213, [⟨0,443⟩]⟩, ⟨209, [⟨0,446⟩]⟩,
    ⟨205, [⟨0,449⟩]⟩, ⟨201, [⟨0,452⟩]⟩,
    ⟨196, [⟨0,455⟩]⟩, ⟨192, [⟨0,458⟩]⟩,
    ⟨187, [⟨0,461⟩]⟩, ⟨182, [⟨0,463⟩]⟩,
    ⟨177, [⟨0,466⟩]⟩, ⟨172, [⟨0,468⟩]⟩,
    ⟨167, [⟨0,470⟩]⟩, ⟨161, [⟨0,473⟩]⟩,
    ⟨155, [⟨0,475⟩]⟩, ⟨150, [⟨0,477⟩]⟩,
    ⟨144, [⟨0,479⟩]⟩, ⟨138, [⟨0,481⟩]⟩,
    ⟨132, [⟨0,483⟩]⟩, ⟨126, [⟨0,485⟩]⟩,
    ⟨119, [⟨0,487⟩]⟩, ⟨113, [⟨0,488⟩]⟩,
    ⟨106, [⟨0,490⟩]⟩, ⟨99, [⟨0,491⟩]⟩,
    ⟨92, [⟨0,493⟩]⟩, ⟨85, [⟨0,494⟩]⟩,
    ⟨78, [⟨7,495⟩]⟩, ⟨70, [⟨13,497⟩]⟩,
    ⟨62, [⟨16,498⟩]⟩, ⟨54, [⟨17,499⟩]⟩,
    ⟨45, [⟨18,500⟩]⟩,
    ⟨36, [⟨19,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment044_480 : Segment quarter 44 480 512 16612 :=
  Segment.checked 480 512 16612 [
    ⟨24, [⟨20,501⟩]⟩, ⟨0, [⟨20,502⟩]⟩,
    ⟨0, [⟨21,503⟩]⟩, ⟨0, [⟨22,503⟩]⟩,
    ⟨0, [⟨23,504⟩]⟩, ⟨0, [⟨24,504⟩]⟩,
    ⟨0, [⟨26,504⟩]⟩, ⟨0, [⟨29,505⟩]⟩,
    ⟨0, [⟨31,505⟩]⟩, ⟨0, [⟨34,505⟩]⟩,
    ⟨0, [⟨38,505⟩]⟩, ⟨0, [⟨42,505⟩]⟩,
    ⟨0, [⟨46,504⟩]⟩, ⟨0, [⟨51,504⟩]⟩,
    ⟨0, [⟨56,504⟩]⟩, ⟨18, [⟨60,503⟩]⟩,
    ⟨31, [⟨65,503⟩]⟩, ⟨42, [⟨0,6⟩, ⟨70,502⟩]⟩,
    ⟨51, [⟨0,24⟩, ⟨74,501⟩]⟩, ⟨60, [⟨0,34⟩, ⟨78,501⟩]⟩,
    ⟨68, [⟨0,42⟩, ⟨81,500⟩]⟩, ⟨76, [⟨0,50⟩, ⟨84,499⟩]⟩,
    ⟨83, [⟨0,58⟩, ⟨86,498⟩]⟩, ⟨91, [⟨0,65⟩, ⟨86,497⟩]⟩,
    ⟨98, [⟨0,75⟩, ⟨84,96⟩, ⟨96,496⟩]⟩, ⟨105, [⟨0,84⟩, ⟨84,96⟩, ⟨96,494⟩]⟩,
    ⟨112, [⟨0,72⟩, ⟨72,96⟩, ⟨96,493⟩]⟩, ⟨119, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩,
    ⟨126, [⟨0,96⟩, ⟨96,144⟩, ⟨144,490⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,144⟩, ⟨144,489⟩]⟩,
    ⟨139, [⟨0,96⟩, ⟨96,144⟩, ⟨144,487⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row044 : Segment quarter 44 0 512 147657 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment044_000 segment044_032) (Segment.join segment044_064 segment044_096)) (Segment.join (Segment.join segment044_128 segment044_160) (Segment.join segment044_192 segment044_224))) (Segment.join (Segment.join (Segment.join segment044_256 segment044_288) (Segment.join segment044_320 segment044_352)) (Segment.join (Segment.join segment044_384 segment044_416) (Segment.join segment044_448 segment044_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_000 : Segment quarter 45 0 32 21524 :=
  Segment.checked 0 32 21524 [
    ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,483⟩]⟩, ⟨161, [⟨0,144⟩, ⟨144,481⟩]⟩,
    ⟨167, [⟨0,144⟩, ⟨144,479⟩]⟩, ⟨172, [⟨0,144⟩, ⟨144,477⟩]⟩,
    ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩, ⟨184, [⟨0,96⟩, ⟨96,192⟩, ⟨192,473⟩]⟩,
    ⟨189, [⟨0,96⟩, ⟨96,192⟩, ⟨192,471⟩]⟩, ⟨195, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨200, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨205, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨210, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨215, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨220, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨224, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨229, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨233, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨237, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨241, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,413⟩]⟩, ⟨272, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,395⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_032 : Segment quarter 45 32 64 18896 :=
  Segment.checked 32 64 18896 [
    ⟨281, [⟨0,192⟩, ⟨192,392⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,388⟩]⟩,
    ⟨284, [⟨0,192⟩, ⟨192,384⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,380⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,372⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,368⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,359⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,355⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,346⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,337⟩]⟩,
    ⟨279, [⟨0,312⟩, ⟨312,332⟩]⟩, ⟨278, [⟨0,312⟩, ⟨312,328⟩]⟩,
    ⟨276, [⟨0,312⟩, ⟨312,323⟩]⟩, ⟨274, [⟨0,312⟩, ⟨312,318⟩]⟩,
    ⟨271, [⟨0,313⟩]⟩, ⟨269, [⟨0,308⟩]⟩,
    ⟨266, [⟨0,303⟩]⟩, ⟨263, [⟨0,298⟩]⟩,
    ⟨260, [⟨0,293⟩]⟩, ⟨257, [⟨0,288⟩]⟩,
    ⟨253, [⟨0,283⟩]⟩, ⟨249, [⟨0,277⟩]⟩,
    ⟨245, [⟨0,272⟩]⟩, ⟨241, [⟨0,266⟩]⟩,
    ⟨237, [⟨0,261⟩]⟩, ⟨232, [⟨0,255⟩]⟩,
    ⟨227, [⟨0,249⟩]⟩,
    ⟨222, [⟨0,243⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_064 : Segment quarter 45 64 96 7395 :=
  Segment.checked 64 96 7395 [
    ⟨217, [⟨0,237⟩]⟩, ⟨211, [⟨0,230⟩]⟩,
    ⟨205, [⟨0,224⟩]⟩, ⟨199, [⟨0,217⟩]⟩,
    ⟨193, [⟨0,210⟩]⟩, ⟨186, [⟨0,203⟩]⟩,
    ⟨179, [⟨0,196⟩]⟩, ⟨172, [⟨0,188⟩]⟩,
    ⟨165, [⟨0,180⟩]⟩, ⟨157, [⟨0,172⟩]⟩,
    ⟨148, [⟨0,163⟩]⟩, ⟨139, [⟨0,154⟩]⟩,
    ⟨130, [⟨0,144⟩]⟩, ⟨120, [⟨0,133⟩]⟩,
    ⟨109, [⟨0,121⟩]⟩, ⟨97, [⟨0,109⟩]⟩,
    ⟨84, [⟨0,94⟩]⟩, ⟨68, [⟨0,76⟩]⟩,
    ⟨47, [⟨0,53⟩]⟩, ⟨0, []⟩,
    ⟨0, [⟨235,280⟩]⟩, ⟨0, [⟨223,290⟩]⟩,
    ⟨0, [⟨214,297⟩]⟩, ⟨0, [⟨206,304⟩]⟩,
    ⟨0, [⟨198,309⟩]⟩, ⟨0, [⟨191,314⟩]⟩,
    ⟨0, [⟨185,318⟩]⟩, ⟨0, [⟨179,322⟩]⟩,
    ⟨0, [⟨173,325⟩]⟩, ⟨0, [⟨167,328⟩]⟩,
    ⟨0, [⟨161,332⟩]⟩,
    ⟨0, [⟨156,334⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_096 : Segment quarter 45 96 128 8715 :=
  Segment.checked 96 128 8715 [
    ⟨0, [⟨150,337⟩]⟩, ⟨0, [⟨145,339⟩]⟩,
    ⟨0, [⟨140,342⟩]⟩, ⟨0, [⟨135,344⟩]⟩,
    ⟨0, [⟨130,346⟩]⟩, ⟨0, [⟨125,348⟩]⟩,
    ⟨0, [⟨121,349⟩]⟩, ⟨0, [⟨116,351⟩]⟩,
    ⟨0, [⟨111,352⟩]⟩, ⟨0, [⟨107,354⟩]⟩,
    ⟨0, [⟨102,355⟩]⟩, ⟨0, [⟨98,356⟩]⟩,
    ⟨0, [⟨94,357⟩]⟩, ⟨0, [⟨90,358⟩]⟩,
    ⟨0, [⟨85,359⟩]⟩, ⟨0, [⟨81,359⟩]⟩,
    ⟨0, [⟨77,360⟩]⟩, ⟨0, [⟨73,360⟩]⟩,
    ⟨0, [⟨69,361⟩]⟩, ⟨0, [⟨66,361⟩]⟩,
    ⟨0, [⟨62,361⟩]⟩, ⟨0, [⟨58,361⟩]⟩,
    ⟨0, [⟨55,361⟩]⟩, ⟨0, [⟨51,360⟩]⟩,
    ⟨0, [⟨48,360⟩]⟩, ⟨0, [⟨45,359⟩]⟩,
    ⟨0, [⟨41,359⟩]⟩, ⟨0, [⟨38,358⟩]⟩,
    ⟨0, [⟨35,357⟩]⟩, ⟨0, [⟨32,357⟩]⟩,
    ⟨0, [⟨29,356⟩]⟩,
    ⟨0, [⟨27,354⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_128 : Segment quarter 45 128 160 11956 :=
  Segment.checked 128 160 11956 [
    ⟨0, [⟨24,353⟩]⟩, ⟨0, [⟨22,352⟩]⟩,
    ⟨0, [⟨19,351⟩]⟩, ⟨0, [⟨17,349⟩]⟩,
    ⟨0, [⟨15,348⟩]⟩, ⟨0, [⟨13,346⟩]⟩,
    ⟨0, [⟨12,344⟩]⟩, ⟨0, [⟨10,342⟩]⟩,
    ⟨0, [⟨9,340⟩]⟩, ⟨0, [⟨9,338⟩]⟩,
    ⟨0, [⟨8,336⟩]⟩, ⟨0, [⟨8,334⟩]⟩,
    ⟨0, [⟨8,331⟩]⟩, ⟨22, [⟨8,329⟩]⟩,
    ⟨45, [⟨8,326⟩]⟩, ⟨60, [⟨8,323⟩]⟩,
    ⟨71, [⟨7,321⟩]⟩, ⟨81, [⟨6,318⟩]⟩,
    ⟨89, [⟨5,315⟩]⟩, ⟨97, [⟨0,311⟩]⟩,
    ⟨104, [⟨0,308⟩]⟩, ⟨110, [⟨0,305⟩]⟩,
    ⟨116, [⟨0,301⟩]⟩, ⟨121, [⟨0,298⟩]⟩,
    ⟨125, [⟨0,294⟩]⟩, ⟨129, [⟨0,290⟩]⟩,
    ⟨133, [⟨0,286⟩]⟩, ⟨137, [⟨0,282⟩]⟩,
    ⟨140, [⟨0,278⟩]⟩, ⟨143, [⟨0,274⟩]⟩,
    ⟨145, [⟨0,269⟩]⟩,
    ⟨147, [⟨0,265⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_160 : Segment quarter 45 160 192 7760 :=
  Segment.checked 160 192 7760 [
    ⟨149, [⟨0,260⟩]⟩, ⟨150, [⟨0,255⟩]⟩,
    ⟨151, [⟨0,250⟩]⟩, ⟨152, [⟨0,245⟩]⟩,
    ⟨152, [⟨0,240⟩]⟩, ⟨152, [⟨0,234⟩]⟩,
    ⟨152, [⟨0,228⟩]⟩, ⟨151, [⟨0,223⟩]⟩,
    ⟨150, [⟨0,217⟩]⟩, ⟨148, [⟨0,210⟩]⟩,
    ⟨146, [⟨0,204⟩]⟩, ⟨143, [⟨0,197⟩]⟩,
    ⟨141, [⟨0,190⟩]⟩, ⟨137, [⟨0,183⟩]⟩,
    ⟨133, [⟨0,175⟩]⟩, ⟨129, [⟨0,167⟩]⟩,
    ⟨124, [⟨0,159⟩]⟩, ⟨119, [⟨0,150⟩]⟩,
    ⟨113, [⟨0,141⟩]⟩, ⟨106, [⟨0,131⟩]⟩,
    ⟨99, [⟨0,120⟩]⟩, ⟨90, [⟨0,108⟩]⟩,
    ⟨80, [⟨0,94⟩]⟩, ⟨67, [⟨0,79⟩]⟩,
    ⟨52, [⟨0,59⟩]⟩, ⟨27, [⟨0,28⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_192 : Segment quarter 45 192 224 0 :=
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
theorem segment045_224 : Segment quarter 45 224 256 0 :=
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
theorem segment045_256 : Segment quarter 45 256 288 0 :=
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
theorem segment045_288 : Segment quarter 45 288 320 4914 :=
  Segment.checked 288 320 4914 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨28, [⟨0,5⟩]⟩, ⟨41, [⟨0,41⟩]⟩,
    ⟨50, [⟨0,57⟩]⟩, ⟨57, [⟨0,69⟩]⟩,
    ⟨63, [⟨0,80⟩]⟩, ⟨67, [⟨0,88⟩]⟩,
    ⟨70, [⟨0,96⟩]⟩, ⟨73, [⟨0,104⟩]⟩,
    ⟨74, [⟨0,110⟩]⟩, ⟨75, [⟨0,116⟩]⟩,
    ⟨74, [⟨0,122⟩]⟩, ⟨73, [⟨0,128⟩]⟩,
    ⟨71, [⟨6,133⟩]⟩, ⟨69, [⟨9,138⟩]⟩,
    ⟨65, [⟨11,142⟩]⟩, ⟨61, [⟨12,147⟩]⟩,
    ⟨55, [⟨12,151⟩]⟩, ⟨48, [⟨12,155⟩]⟩,
    ⟨38, [⟨12,159⟩]⟩, ⟨24, [⟨12,162⟩]⟩,
    ⟨0, [⟨12,165⟩]⟩, ⟨0, [⟨12,169⟩]⟩,
    ⟨0, [⟨12,171⟩]⟩, ⟨0, [⟨12,174⟩]⟩,
    ⟨0, [⟨13,177⟩]⟩, ⟨0, [⟨14,179⟩]⟩,
    ⟨0, [⟨15,181⟩]⟩, ⟨0, [⟨17,183⟩]⟩,
    ⟨0, [⟨20,185⟩]⟩,
    ⟨0, [⟨22,186⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_320 : Segment quarter 45 320 352 2103 :=
  Segment.checked 320 352 2103 [
    ⟨0, [⟨25,188⟩]⟩, ⟨0, [⟨28,189⟩]⟩,
    ⟨0, [⟨31,190⟩]⟩, ⟨0, [⟨35,191⟩]⟩,
    ⟨0, [⟨39,191⟩]⟩, ⟨0, [⟨43,192⟩]⟩,
    ⟨0, [⟨47,192⟩]⟩, ⟨0, [⟨52,191⟩]⟩,
    ⟨0, [⟨57,190⟩]⟩, ⟨0, [⟨62,189⟩]⟩,
    ⟨0, [⟨68,188⟩]⟩, ⟨0, [⟨74,186⟩]⟩,
    ⟨0, [⟨81,184⟩]⟩, ⟨0, [⟨88,181⟩]⟩,
    ⟨0, [⟨96,177⟩]⟩, ⟨0, [⟨106,171⟩]⟩,
    ⟨0, [⟨118,163⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_352 : Segment quarter 45 352 384 0 :=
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
theorem segment045_384 : Segment quarter 45 384 416 8528 :=
  Segment.checked 384 416 8528 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨32, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨95, [⟨0,109⟩]⟩,
    ⟨108, [⟨0,124⟩]⟩, ⟨119, [⟨0,137⟩]⟩,
    ⟨130, [⟨0,150⟩]⟩, ⟨140, [⟨0,161⟩]⟩,
    ⟨148, [⟨0,172⟩]⟩, ⟨157, [⟨0,182⟩]⟩,
    ⟨165, [⟨0,191⟩]⟩, ⟨172, [⟨0,200⟩]⟩,
    ⟨179, [⟨0,209⟩]⟩, ⟨185, [⟨0,217⟩]⟩,
    ⟨191, [⟨0,225⟩]⟩, ⟨197, [⟨0,233⟩]⟩,
    ⟨202, [⟨0,241⟩]⟩, ⟨208, [⟨0,248⟩]⟩,
    ⟨212, [⟨0,255⟩]⟩, ⟨217, [⟨0,262⟩]⟩,
    ⟨221, [⟨0,269⟩]⟩, ⟨225, [⟨0,275⟩]⟩,
    ⟨229, [⟨0,282⟩]⟩,
    ⟨232, [⟨0,288⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_416 : Segment quarter 45 416 448 19742 :=
  Segment.checked 416 448 19742 [
    ⟨236, [⟨0,294⟩]⟩, ⟨238, [⟨0,300⟩]⟩,
    ⟨241, [⟨0,306⟩]⟩, ⟨244, [⟨0,312⟩]⟩,
    ⟨246, [⟨0,317⟩]⟩, ⟨248, [⟨0,323⟩]⟩,
    ⟨250, [⟨0,328⟩]⟩, ⟨251, [⟨0,334⟩]⟩,
    ⟨253, [⟨0,339⟩]⟩, ⟨254, [⟨0,344⟩]⟩,
    ⟨255, [⟨0,349⟩]⟩, ⟨255, [⟨0,354⟩]⟩,
    ⟨256, [⟨0,359⟩]⟩, ⟨256, [⟨0,363⟩]⟩,
    ⟨256, [⟨0,368⟩]⟩, ⟨255, [⟨0,373⟩]⟩,
    ⟨255, [⟨0,377⟩]⟩, ⟨254, [⟨0,382⟩]⟩,
    ⟨253, [⟨0,386⟩]⟩, ⟨251, [⟨0,390⟩]⟩,
    ⟨250, [⟨0,394⟩]⟩, ⟨248, [⟨0,399⟩]⟩,
    ⟨247, [⟨0,403⟩]⟩, ⟨245, [⟨0,406⟩]⟩,
    ⟨242, [⟨0,410⟩]⟩, ⟨240, [⟨0,414⟩]⟩,
    ⟨237, [⟨0,418⟩]⟩, ⟨235, [⟨0,421⟩]⟩,
    ⟨232, [⟨0,425⟩]⟩, ⟨229, [⟨0,428⟩]⟩,
    ⟨225, [⟨0,432⟩]⟩,
    ⟨222, [⟨0,435⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_448 : Segment quarter 45 448 480 19509 :=
  Segment.checked 448 480 19509 [
    ⟨218, [⟨0,438⟩]⟩, ⟨215, [⟨0,442⟩]⟩,
    ⟨211, [⟨0,445⟩]⟩, ⟨207, [⟨0,448⟩]⟩,
    ⟨203, [⟨0,451⟩]⟩, ⟨198, [⟨0,453⟩]⟩,
    ⟨194, [⟨0,456⟩]⟩, ⟨189, [⟨0,459⟩]⟩,
    ⟨184, [⟨0,462⟩]⟩, ⟨179, [⟨0,464⟩]⟩,
    ⟨174, [⟨0,467⟩]⟩, ⟨169, [⟨0,469⟩]⟩,
    ⟨163, [⟨0,471⟩]⟩, ⟨158, [⟨0,474⟩]⟩,
    ⟨152, [⟨0,476⟩]⟩, ⟨146, [⟨0,478⟩]⟩,
    ⟨140, [⟨0,480⟩]⟩, ⟨134, [⟨0,482⟩]⟩,
    ⟨128, [⟨0,484⟩]⟩, ⟨122, [⟨0,485⟩]⟩,
    ⟨115, [⟨0,487⟩]⟩, ⟨109, [⟨0,489⟩]⟩,
    ⟨102, [⟨0,490⟩]⟩, ⟨95, [⟨0,492⟩]⟩,
    ⟨88, [⟨0,493⟩]⟩, ⟨81, [⟨0,494⟩]⟩,
    ⟨73, [⟨11,496⟩]⟩, ⟨66, [⟨14,497⟩]⟩,
    ⟨57, [⟨16,498⟩]⟩, ⟨49, [⟨18,499⟩]⟩,
    ⟨39, [⟨19,500⟩]⟩,
    ⟨28, [⟨19,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment045_480 : Segment quarter 45 480 512 16653 :=
  Segment.checked 480 512 16653 [
    ⟨12, [⟨20,501⟩]⟩, ⟨0, [⟨20,502⟩]⟩,
    ⟨0, [⟨21,503⟩]⟩, ⟨0, [⟨22,503⟩]⟩,
    ⟨0, [⟨23,504⟩]⟩, ⟨0, [⟨25,504⟩]⟩,
    ⟨0, [⟨27,504⟩]⟩, ⟨0, [⟨30,504⟩]⟩,
    ⟨0, [⟨33,505⟩]⟩, ⟨0, [⟨36,505⟩]⟩,
    ⟨0, [⟨40,504⟩]⟩, ⟨0, [⟨44,504⟩]⟩,
    ⟨0, [⟨48,504⟩]⟩, ⟨0, [⟨53,504⟩]⟩,
    ⟨0, [⟨58,503⟩]⟩, ⟨24, [⟨63,503⟩]⟩,
    ⟨36, [⟨67,502⟩]⟩, ⟨46, [⟨0,17⟩, ⟨72,501⟩]⟩,
    ⟨55, [⟨0,30⟩, ⟨76,501⟩]⟩, ⟨63, [⟨0,39⟩, ⟨80,500⟩]⟩,
    ⟨71, [⟨0,46⟩, ⟨83,499⟩]⟩, ⟨79, [⟨0,54⟩, ⟨86,498⟩]⟩,
    ⟨87, [⟨0,61⟩, ⟨87,497⟩]⟩, ⟨94, [⟨0,70⟩, ⟨87,496⟩]⟩,
    ⟨101, [⟨0,78⟩, ⟨78,84⟩, ⟨84,96⟩, ⟨96,495⟩]⟩, ⟨108, [⟨0,72⟩, ⟨72,96⟩, ⟨96,494⟩]⟩,
    ⟨115, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩, ⟨122, [⟨0,96⟩, ⟨96,144⟩, ⟨144,491⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,144⟩, ⟨144,489⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,144⟩, ⟨144,488⟩]⟩,
    ⟨142, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,484⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row045 : Segment quarter 45 0 512 147695 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment045_000 segment045_032) (Segment.join segment045_064 segment045_096)) (Segment.join (Segment.join segment045_128 segment045_160) (Segment.join segment045_192 segment045_224))) (Segment.join (Segment.join (Segment.join segment045_256 segment045_288) (Segment.join segment045_320 segment045_352)) (Segment.join (Segment.join segment045_384 segment045_416) (Segment.join segment045_448 segment045_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_000 : Segment quarter 46 0 32 21541 :=
  Segment.checked 0 32 21541 [
    ⟨158, [⟨0,144⟩, ⟨144,481⟩]⟩, ⟨164, [⟨0,144⟩, ⟨144,480⟩]⟩,
    ⟨170, [⟨0,144⟩, ⟨144,478⟩]⟩, ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩,
    ⟨181, [⟨0,96⟩, ⟨96,192⟩, ⟨192,474⟩]⟩, ⟨187, [⟨0,96⟩, ⟨96,192⟩, ⟨192,471⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨198, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨203, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨208, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨213, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨218, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨222, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨227, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨231, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨235, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨239, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨243, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,411⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,408⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,404⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,393⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_032 : Segment quarter 46 32 64 18801 :=
  Segment.checked 32 64 18801 [
    ⟨282, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨283, [⟨0,192⟩, ⟨192,386⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,374⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,357⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,353⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,348⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,344⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,339⟩]⟩, ⟨281, [⟨0,312⟩, ⟨312,335⟩]⟩,
    ⟨279, [⟨0,312⟩, ⟨312,330⟩]⟩, ⟨277, [⟨0,312⟩, ⟨312,325⟩]⟩,
    ⟨275, [⟨0,312⟩, ⟨312,321⟩]⟩, ⟨273, [⟨0,315⟩, ⟨315,316⟩]⟩,
    ⟨270, [⟨0,311⟩]⟩, ⟨268, [⟨0,306⟩]⟩,
    ⟨265, [⟨0,301⟩]⟩, ⟨262, [⟨0,296⟩]⟩,
    ⟨259, [⟨0,291⟩]⟩, ⟨255, [⟨0,285⟩]⟩,
    ⟨252, [⟨0,280⟩]⟩, ⟨248, [⟨0,275⟩]⟩,
    ⟨244, [⟨0,269⟩]⟩, ⟨239, [⟨0,264⟩]⟩,
    ⟨235, [⟨0,258⟩]⟩, ⟨230, [⟨0,252⟩]⟩,
    ⟨225, [⟨0,246⟩]⟩,
    ⟨220, [⟨0,240⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_064 : Segment quarter 46 64 96 7411 :=
  Segment.checked 64 96 7411 [
    ⟨214, [⟨0,234⟩]⟩, ⟨209, [⟨0,227⟩]⟩,
    ⟨203, [⟨0,221⟩]⟩, ⟨197, [⟨0,214⟩]⟩,
    ⟨190, [⟨0,207⟩]⟩, ⟨183, [⟨0,200⟩]⟩,
    ⟨176, [⟨0,193⟩]⟩, ⟨169, [⟨0,185⟩]⟩,
    ⟨161, [⟨0,177⟩]⟩, ⟨153, [⟨0,168⟩]⟩,
    ⟨145, [⟨0,159⟩]⟩, ⟨136, [⟨0,150⟩]⟩,
    ⟨126, [⟨0,139⟩]⟩, ⟨116, [⟨0,128⟩]⟩,
    ⟨104, [⟨0,116⟩]⟩, ⟨92, [⟨0,103⟩]⟩,
    ⟨77, [⟨0,87⟩]⟩, ⟨60, [⟨0,68⟩]⟩,
    ⟨36, [⟨0,40⟩]⟩, ⟨0, [⟨236,281⟩]⟩,
    ⟨0, [⟨224,291⟩]⟩, ⟨0, [⟨215,298⟩]⟩,
    ⟨0, [⟨207,304⟩]⟩, ⟨0, [⟨199,310⟩]⟩,
    ⟨0, [⟨192,314⟩]⟩, ⟨0, [⟨186,319⟩]⟩,
    ⟨0, [⟨180,323⟩]⟩, ⟨0, [⟨174,326⟩]⟩,
    ⟨0, [⟨168,329⟩]⟩, ⟨0, [⟨162,332⟩]⟩,
    ⟨0, [⟨157,335⟩]⟩,
    ⟨0, [⟨152,338⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_096 : Segment quarter 46 96 128 8859 :=
  Segment.checked 96 128 8859 [
    ⟨0, [⟨147,340⟩]⟩, ⟨0, [⟨141,343⟩]⟩,
    ⟨0, [⟨136,345⟩]⟩, ⟨0, [⟨131,347⟩]⟩,
    ⟨0, [⟨127,349⟩]⟩, ⟨0, [⟨122,350⟩]⟩,
    ⟨0, [⟨117,352⟩]⟩, ⟨0, [⟨113,353⟩]⟩,
    ⟨0, [⟨108,355⟩]⟩, ⟨0, [⟨104,356⟩]⟩,
    ⟨0, [⟨99,357⟩]⟩, ⟨0, [⟨95,358⟩]⟩,
    ⟨0, [⟨91,359⟩]⟩, ⟨0, [⟨87,360⟩]⟩,
    ⟨0, [⟨83,361⟩]⟩, ⟨0, [⟨78,361⟩]⟩,
    ⟨0, [⟨75,362⟩]⟩, ⟨0, [⟨71,362⟩]⟩,
    ⟨0, [⟨67,362⟩]⟩, ⟨0, [⟨63,362⟩]⟩,
    ⟨0, [⟨59,362⟩]⟩, ⟨0, [⟨56,362⟩]⟩,
    ⟨0, [⟨52,362⟩]⟩, ⟨0, [⟨49,362⟩]⟩,
    ⟨0, [⟨46,361⟩]⟩, ⟨0, [⟨42,361⟩]⟩,
    ⟨0, [⟨39,360⟩]⟩, ⟨0, [⟨36,359⟩]⟩,
    ⟨0, [⟨33,358⟩]⟩, ⟨0, [⟨30,357⟩]⟩,
    ⟨0, [⟨28,356⟩]⟩,
    ⟨0, [⟨25,355⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_128 : Segment quarter 46 128 160 12053 :=
  Segment.checked 128 160 12053 [
    ⟨0, [⟨22,354⟩]⟩, ⟨0, [⟨20,353⟩]⟩,
    ⟨0, [⟨18,351⟩]⟩, ⟨0, [⟨16,350⟩]⟩,
    ⟨0, [⟨14,348⟩]⟩, ⟨0, [⟨12,346⟩]⟩,
    ⟨0, [⟨11,344⟩]⟩, ⟨0, [⟨10,343⟩]⟩,
    ⟨0, [⟨9,341⟩]⟩, ⟨0, [⟨8,338⟩]⟩,
    ⟨0, [⟨8,336⟩]⟩, ⟨0, [⟨8,334⟩]⟩,
    ⟨0, [⟨8,331⟩]⟩, ⟨39, [⟨8,329⟩]⟩,
    ⟨55, [⟨8,326⟩]⟩, ⟨68, [⟨7,323⟩]⟩,
    ⟨78, [⟨7,320⟩]⟩, ⟨87, [⟨6,317⟩]⟩,
    ⟨95, [⟨2,314⟩]⟩, ⟨102, [⟨0,311⟩]⟩,
    ⟨108, [⟨0,308⟩]⟩, ⟨114, [⟨0,304⟩]⟩,
    ⟨119, [⟨0,301⟩]⟩, ⟨124, [⟨0,297⟩]⟩,
    ⟨128, [⟨0,293⟩]⟩, ⟨132, [⟨0,289⟩]⟩,
    ⟨136, [⟨0,285⟩]⟩, ⟨139, [⟨0,281⟩]⟩,
    ⟨142, [⟨0,277⟩]⟩, ⟨145, [⟨0,273⟩]⟩,
    ⟨147, [⟨0,268⟩]⟩,
    ⟨149, [⟨0,263⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_160 : Segment quarter 46 160 192 7598 :=
  Segment.checked 160 192 7598 [
    ⟨150, [⟨0,259⟩]⟩, ⟨152, [⟨0,254⟩]⟩,
    ⟨152, [⟨0,249⟩]⟩, ⟨153, [⟨0,243⟩]⟩,
    ⟨153, [⟨0,238⟩]⟩, ⟨153, [⟨0,232⟩]⟩,
    ⟨152, [⟨0,227⟩]⟩, ⟨151, [⟨0,221⟩]⟩,
    ⟨150, [⟨0,215⟩]⟩, ⟨148, [⟨0,208⟩]⟩,
    ⟨146, [⟨0,202⟩]⟩, ⟨143, [⟨0,195⟩]⟩,
    ⟨140, [⟨0,188⟩]⟩, ⟨136, [⟨0,180⟩]⟩,
    ⟨132, [⟨0,172⟩]⟩, ⟨128, [⟨0,164⟩]⟩,
    ⟨123, [⟨0,156⟩]⟩, ⟨117, [⟨0,147⟩]⟩,
    ⟨111, [⟨0,137⟩]⟩, ⟨104, [⟨0,127⟩]⟩,
    ⟨96, [⟨0,115⟩]⟩, ⟨86, [⟨0,103⟩]⟩,
    ⟨75, [⟨0,89⟩]⟩, ⟨62, [⟨0,71⟩]⟩,
    ⟨44, [⟨0,49⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_192 : Segment quarter 46 192 224 0 :=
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
theorem segment046_224 : Segment quarter 46 224 256 0 :=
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
theorem segment046_256 : Segment quarter 46 256 288 0 :=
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
theorem segment046_288 : Segment quarter 46 288 320 4919 :=
  Segment.checked 288 320 4919 [
    ⟨0, []⟩, ⟨13, []⟩,
    ⟨34, [⟨0,26⟩]⟩, ⟨45, [⟨0,48⟩]⟩,
    ⟨53, [⟨0,62⟩]⟩, ⟨59, [⟨0,73⟩]⟩,
    ⟨64, [⟨0,83⟩]⟩, ⟨68, [⟨0,91⟩]⟩,
    ⟨71, [⟨0,99⟩]⟩, ⟨73, [⟨0,106⟩]⟩,
    ⟨74, [⟨0,112⟩]⟩, ⟨74, [⟨0,118⟩]⟩,
    ⟨73, [⟨0,124⟩]⟩, ⟨71, [⟨4,129⟩]⟩,
    ⟨69, [⟨8,134⟩]⟩, ⟨66, [⟨10,139⟩]⟩,
    ⟨62, [⟨12,143⟩]⟩, ⟨57, [⟨12,148⟩]⟩,
    ⟨50, [⟨13,152⟩]⟩, ⟨42, [⟨13,155⟩]⟩,
    ⟨30, [⟨13,159⟩]⟩, ⟨0, [⟨12,162⟩]⟩,
    ⟨0, [⟨12,166⟩]⟩, ⟨0, [⟨12,168⟩]⟩,
    ⟨0, [⟨12,171⟩]⟩, ⟨0, [⟨13,174⟩]⟩,
    ⟨0, [⟨14,176⟩]⟩, ⟨0, [⟨15,178⟩]⟩,
    ⟨0, [⟨17,180⟩]⟩, ⟨0, [⟨19,182⟩]⟩,
    ⟨0, [⟨21,184⟩]⟩,
    ⟨0, [⟨24,185⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_320 : Segment quarter 46 320 352 1919 :=
  Segment.checked 320 352 1919 [
    ⟨0, [⟨27,186⟩]⟩, ⟨0, [⟨30,187⟩]⟩,
    ⟨0, [⟨34,188⟩]⟩, ⟨0, [⟨38,189⟩]⟩,
    ⟨0, [⟨42,189⟩]⟩, ⟨0, [⟨46,189⟩]⟩,
    ⟨0, [⟨51,189⟩]⟩, ⟨0, [⟨56,188⟩]⟩,
    ⟨0, [⟨61,187⟩]⟩, ⟨0, [⟨67,186⟩]⟩,
    ⟨0, [⟨73,184⟩]⟩, ⟨0, [⟨80,182⟩]⟩,
    ⟨0, [⟨87,179⟩]⟩, ⟨0, [⟨95,175⟩]⟩,
    ⟨0, [⟨105,169⟩]⟩, ⟨0, [⟨117,161⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_352 : Segment quarter 46 352 384 0 :=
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
theorem segment046_384 : Segment quarter 46 384 416 8719 :=
  Segment.checked 384 416 8719 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨69, [⟨0,78⟩]⟩,
    ⟨86, [⟨0,98⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨113, [⟨0,129⟩]⟩, ⟨124, [⟨0,142⟩]⟩,
    ⟨134, [⟨0,154⟩]⟩, ⟨143, [⟨0,165⟩]⟩,
    ⟨152, [⟨0,176⟩]⟩, ⟨160, [⟨0,186⟩]⟩,
    ⟨167, [⟨0,195⟩]⟩, ⟨175, [⟨0,204⟩]⟩,
    ⟨181, [⟨0,212⟩]⟩, ⟨188, [⟨0,221⟩]⟩,
    ⟨194, [⟨0,229⟩]⟩, ⟨199, [⟨0,236⟩]⟩,
    ⟨204, [⟨0,244⟩]⟩, ⟨209, [⟨0,251⟩]⟩,
    ⟨214, [⟨0,258⟩]⟩, ⟨218, [⟨0,265⟩]⟩,
    ⟨223, [⟨0,271⟩]⟩, ⟨226, [⟨0,278⟩]⟩,
    ⟨230, [⟨0,284⟩]⟩,
    ⟨233, [⟨0,290⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_416 : Segment quarter 46 416 448 19779 :=
  Segment.checked 416 448 19779 [
    ⟨237, [⟨0,297⟩]⟩, ⟨239, [⟨0,303⟩]⟩,
    ⟨242, [⟨0,308⟩]⟩, ⟨244, [⟨0,314⟩]⟩,
    ⟨247, [⟨0,320⟩]⟩, ⟨248, [⟨0,325⟩]⟩,
    ⟨250, [⟨0,330⟩]⟩, ⟨252, [⟨0,336⟩]⟩,
    ⟨253, [⟨0,341⟩]⟩, ⟨254, [⟨0,346⟩]⟩,
    ⟨255, [⟨0,351⟩]⟩, ⟨255, [⟨0,356⟩]⟩,
    ⟨255, [⟨0,361⟩]⟩, ⟨255, [⟨0,365⟩]⟩,
    ⟨255, [⟨0,370⟩]⟩, ⟨254, [⟨0,375⟩]⟩,
    ⟨254, [⟨0,379⟩]⟩, ⟨253, [⟨0,383⟩]⟩,
    ⟨252, [⟨0,388⟩]⟩, ⟨250, [⟨0,392⟩]⟩,
    ⟨249, [⟨0,396⟩]⟩, ⟨247, [⟨0,400⟩]⟩,
    ⟨245, [⟨0,404⟩]⟩, ⟨243, [⟨0,408⟩]⟩,
    ⟨241, [⟨0,412⟩]⟩, ⟨238, [⟨0,416⟩]⟩,
    ⟨236, [⟨0,419⟩]⟩, ⟨233, [⟨0,423⟩]⟩,
    ⟨230, [⟨0,426⟩]⟩, ⟨227, [⟨0,430⟩]⟩,
    ⟨223, [⟨0,433⟩]⟩,
    ⟨220, [⟨0,436⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_448 : Segment quarter 46 448 480 19397 :=
  Segment.checked 448 480 19397 [
    ⟨216, [⟨0,440⟩]⟩, ⟨212, [⟨0,443⟩]⟩,
    ⟨208, [⟨0,446⟩]⟩, ⟨204, [⟨0,449⟩]⟩,
    ⟨200, [⟨0,452⟩]⟩, ⟨195, [⟨0,455⟩]⟩,
    ⟨191, [⟨0,457⟩]⟩, ⟨186, [⟨0,460⟩]⟩,
    ⟨181, [⟨0,463⟩]⟩, ⟨176, [⟨0,465⟩]⟩,
    ⟨171, [⟨0,468⟩]⟩, ⟨166, [⟨0,470⟩]⟩,
    ⟨160, [⟨0,472⟩]⟩, ⟨155, [⟨0,474⟩]⟩,
    ⟨149, [⟨0,476⟩]⟩, ⟨143, [⟨0,479⟩]⟩,
    ⟨137, [⟨0,481⟩]⟩, ⟨131, [⟨0,482⟩]⟩,
    ⟨124, [⟨0,484⟩]⟩, ⟨118, [⟨0,486⟩]⟩,
    ⟨112, [⟨0,488⟩]⟩, ⟨105, [⟨0,489⟩]⟩,
    ⟨98, [⟨0,491⟩]⟩, ⟨91, [⟨0,492⟩]⟩,
    ⟨84, [⟨0,494⟩]⟩, ⟨76, [⟨9,495⟩]⟩,
    ⟨69, [⟨13,496⟩]⟩, ⟨61, [⟨16,497⟩]⟩,
    ⟨52, [⟨17,498⟩]⟩, ⟨43, [⟨18,499⟩]⟩,
    ⟨33, [⟨19,500⟩]⟩,
    ⟨19, [⟨19,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment046_480 : Segment quarter 46 480 512 16706 :=
  Segment.checked 480 512 16706 [
    ⟨0, [⟨20,502⟩]⟩, ⟨0, [⟨20,502⟩]⟩,
    ⟨0, [⟨21,503⟩]⟩, ⟨0, [⟨22,503⟩]⟩,
    ⟨0, [⟨24,504⟩]⟩, ⟨0, [⟨26,504⟩]⟩,
    ⟨0, [⟨28,504⟩]⟩, ⟨0, [⟨31,504⟩]⟩,
    ⟨0, [⟨34,504⟩]⟩, ⟨0, [⟨38,504⟩]⟩,
    ⟨0, [⟨42,504⟩]⟩, ⟨0, [⟨46,504⟩]⟩,
    ⟨0, [⟨51,504⟩]⟩, ⟨0, [⟨55,503⟩]⟩,
    ⟨14, [⟨60,503⟩]⟩, ⟨29, [⟨65,502⟩]⟩,
    ⟨40, [⟨0,5⟩, ⟨70,501⟩]⟩, ⟨50, [⟨0,24⟩, ⟨74,501⟩]⟩,
    ⟨59, [⟨0,35⟩, ⟨78,500⟩]⟩, ⟨67, [⟨0,43⟩, ⟨82,499⟩]⟩,
    ⟨75, [⟨0,50⟩, ⟨85,498⟩]⟩, ⟨83, [⟨0,58⟩, ⟨87,497⟩]⟩,
    ⟨90, [⟨0,65⟩, ⟨87,496⟩]⟩, ⟨98, [⟨0,74⟩, ⟨87,192⟩, ⟨192,495⟩]⟩,
    ⟨105, [⟨0,84⟩, ⟨84,96⟩, ⟨96,494⟩]⟩, ⟨112, [⟨0,72⟩, ⟨72,96⟩, ⟨96,493⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,144⟩, ⟨144,491⟩]⟩, ⟨125, [⟨0,96⟩, ⟨96,144⟩, ⟨144,490⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,144⟩, ⟨144,488⟩]⟩, ⟨139, [⟨0,96⟩, ⟨96,144⟩, ⟨144,487⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,144⟩, ⟨144,485⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,144⟩, ⟨144,483⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row046 : Segment quarter 46 0 512 147702 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment046_000 segment046_032) (Segment.join segment046_064 segment046_096)) (Segment.join (Segment.join segment046_128 segment046_160) (Segment.join segment046_192 segment046_224))) (Segment.join (Segment.join (Segment.join segment046_256 segment046_288) (Segment.join segment046_320 segment046_352)) (Segment.join (Segment.join segment046_384 segment046_416) (Segment.join segment046_448 segment046_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_000 : Segment quarter 47 0 32 21550 :=
  Segment.checked 0 32 21550 [
    ⟨161, [⟨0,144⟩, ⟨144,480⟩]⟩, ⟨167, [⟨0,144⟩, ⟨144,478⟩]⟩,
    ⟨173, [⟨0,144⟩, ⟨144,476⟩]⟩, ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,474⟩]⟩,
    ⟨184, [⟨0,96⟩, ⟨96,192⟩, ⟨192,472⟩]⟩, ⟨190, [⟨0,96⟩, ⟨96,192⟩, ⟨192,470⟩]⟩,
    ⟨195, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨205, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨215, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨220, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,423⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,420⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,413⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,406⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,402⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,391⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_032 : Segment quarter 47 32 64 18690 :=
  Segment.checked 32 64 18690 [
    ⟨283, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,379⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,375⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,371⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,367⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨286, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨286, [⟨0,288⟩, ⟨288,355⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,346⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,341⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,337⟩]⟩, ⟨280, [⟨0,312⟩, ⟨312,332⟩]⟩,
    ⟨278, [⟨0,312⟩, ⟨312,328⟩]⟩, ⟨276, [⟨0,312⟩, ⟨312,323⟩]⟩,
    ⟨274, [⟨0,312⟩, ⟨312,318⟩]⟩, ⟨272, [⟨0,313⟩]⟩,
    ⟨269, [⟨0,308⟩]⟩, ⟨267, [⟨0,303⟩]⟩,
    ⟨264, [⟨0,298⟩]⟩, ⟨261, [⟨0,293⟩]⟩,
    ⟨257, [⟨0,288⟩]⟩, ⟨254, [⟨0,283⟩]⟩,
    ⟨250, [⟨0,277⟩]⟩, ⟨246, [⟨0,272⟩]⟩,
    ⟨242, [⟨0,266⟩]⟩, ⟨237, [⟨0,261⟩]⟩,
    ⟨233, [⟨0,255⟩]⟩, ⟨228, [⟨0,249⟩]⟩,
    ⟨223, [⟨0,243⟩]⟩,
    ⟨218, [⟨0,237⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_064 : Segment quarter 47 64 96 7410 :=
  Segment.checked 64 96 7410 [
    ⟨212, [⟨0,231⟩]⟩, ⟨206, [⟨0,224⟩]⟩,
    ⟨200, [⟨0,218⟩]⟩, ⟨194, [⟨0,211⟩]⟩,
    ⟨187, [⟨0,204⟩]⟩, ⟨181, [⟨0,197⟩]⟩,
    ⟨173, [⟨0,189⟩]⟩, ⟨166, [⟨0,181⟩]⟩,
    ⟨158, [⟨0,173⟩]⟩, ⟨150, [⟨0,164⟩]⟩,
    ⟨141, [⟨0,155⟩]⟩, ⟨132, [⟨0,145⟩]⟩,
    ⟨122, [⟨0,135⟩]⟩, ⟨111, [⟨0,124⟩]⟩,
    ⟨99, [⟨0,111⟩]⟩, ⟨86, [⟨0,97⟩]⟩,
    ⟨71, [⟨0,80⟩]⟩, ⟨52, [⟨0,58⟩]⟩,
    ⟨20, [⟨0,19⟩, ⟨238,281⟩]⟩, ⟨0, [⟨225,292⟩]⟩,
    ⟨0, [⟨216,299⟩]⟩, ⟨0, [⟨208,305⟩]⟩,
    ⟨0, [⟨201,310⟩]⟩, ⟨0, [⟨194,315⟩]⟩,
    ⟨0, [⟨187,319⟩]⟩, ⟨0, [⟨181,323⟩]⟩,
    ⟨0, [⟨175,327⟩]⟩, ⟨0, [⟨169,330⟩]⟩,
    ⟨0, [⟨164,333⟩]⟩, ⟨0, [⟨158,336⟩]⟩,
    ⟨0, [⟨153,339⟩]⟩,
    ⟨0, [⟨148,341⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_096 : Segment quarter 47 96 128 9005 :=
  Segment.checked 96 128 9005 [
    ⟨0, [⟨143,344⟩]⟩, ⟨0, [⟨138,346⟩]⟩,
    ⟨0, [⟨133,348⟩]⟩, ⟨0, [⟨128,350⟩]⟩,
    ⟨0, [⟨123,351⟩]⟩, ⟨0, [⟨119,353⟩]⟩,
    ⟨0, [⟨114,355⟩]⟩, ⟨0, [⟨109,356⟩]⟩,
    ⟨0, [⟨105,357⟩]⟩, ⟨0, [⟨101,358⟩]⟩,
    ⟨0, [⟨96,359⟩]⟩, ⟨0, [⟨92,360⟩]⟩,
    ⟨0, [⟨88,361⟩]⟩, ⟨0, [⟨84,362⟩]⟩,
    ⟨0, [⟨80,362⟩]⟩, ⟨0, [⟨76,363⟩]⟩,
    ⟨0, [⟨72,363⟩]⟩, ⟨0, [⟨68,364⟩]⟩,
    ⟨0, [⟨64,364⟩]⟩, ⟨0, [⟨61,364⟩]⟩,
    ⟨0, [⟨57,364⟩]⟩, ⟨0, [⟨53,363⟩]⟩,
    ⟨0, [⟨50,363⟩]⟩, ⟨0, [⟨47,363⟩]⟩,
    ⟨0, [⟨43,362⟩]⟩, ⟨0, [⟨40,362⟩]⟩,
    ⟨0, [⟨37,361⟩]⟩, ⟨0, [⟨34,360⟩]⟩,
    ⟨0, [⟨31,359⟩]⟩, ⟨0, [⟨28,358⟩]⟩,
    ⟨0, [⟨26,357⟩]⟩,
    ⟨0, [⟨23,356⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_128 : Segment quarter 47 128 160 12171 :=
  Segment.checked 128 160 12171 [
    ⟨0, [⟨21,355⟩]⟩, ⟨0, [⟨19,353⟩]⟩,
    ⟨0, [⟨16,352⟩]⟩, ⟨0, [⟨15,350⟩]⟩,
    ⟨0, [⟨13,348⟩]⟩, ⟨0, [⟨11,347⟩]⟩,
    ⟨0, [⟨10,345⟩]⟩, ⟨0, [⟨9,343⟩]⟩,
    ⟨0, [⟨8,341⟩]⟩, ⟨0, [⟨8,338⟩]⟩,
    ⟨0, [⟨8,336⟩]⟩, ⟨0, [⟨8,334⟩]⟩,
    ⟨31, [⟨8,331⟩]⟩, ⟨50, [⟨8,329⟩]⟩,
    ⟨64, [⟨8,326⟩]⟩, ⟨75, [⟨7,323⟩]⟩,
    ⟨84, [⟨6,320⟩]⟩, ⟨92, [⟨4,317⟩]⟩,
    ⟨100, [⟨0,314⟩]⟩, ⟨106, [⟨0,310⟩]⟩,
    ⟨112, [⟨0,307⟩]⟩, ⟨118, [⟨0,304⟩]⟩,
    ⟨123, [⟨0,300⟩]⟩, ⟨127, [⟨0,296⟩]⟩,
    ⟨131, [⟨0,292⟩]⟩, ⟨135, [⟨0,288⟩]⟩,
    ⟨139, [⟨0,284⟩]⟩, ⟨142, [⟨0,280⟩]⟩,
    ⟨144, [⟨0,276⟩]⟩, ⟨147, [⟨0,271⟩]⟩,
    ⟨149, [⟨0,267⟩]⟩,
    ⟨150, [⟨0,262⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_160 : Segment quarter 47 160 192 7474 :=
  Segment.checked 160 192 7474 [
    ⟨152, [⟨0,257⟩]⟩, ⟨153, [⟨0,252⟩]⟩,
    ⟨154, [⟨0,247⟩]⟩, ⟨154, [⟨0,242⟩]⟩,
    ⟨154, [⟨0,236⟩]⟩, ⟨153, [⟨0,231⟩]⟩,
    ⟨153, [⟨0,225⟩]⟩, ⟨151, [⟨0,219⟩]⟩,
    ⟨150, [⟨0,212⟩]⟩, ⟨148, [⟨0,206⟩]⟩,
    ⟨145, [⟨0,199⟩]⟩, ⟨142, [⟨0,192⟩]⟩,
    ⟨139, [⟨0,185⟩]⟩, ⟨135, [⟨0,178⟩]⟩,
    ⟨131, [⟨0,170⟩]⟩, ⟨126, [⟨0,161⟩]⟩,
    ⟨121, [⟨0,153⟩]⟩, ⟨115, [⟨0,143⟩]⟩,
    ⟨108, [⟨0,133⟩]⟩, ⟨101, [⟨0,123⟩]⟩,
    ⟨92, [⟨0,111⟩]⟩, ⟨82, [⟨0,98⟩]⟩,
    ⟨70, [⟨0,82⟩]⟩, ⟨56, [⟨0,64⟩]⟩,
    ⟨34, [⟨0,36⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_192 : Segment quarter 47 192 224 0 :=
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
theorem segment047_224 : Segment quarter 47 224 256 0 :=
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
theorem segment047_256 : Segment quarter 47 256 288 0 :=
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
theorem segment047_288 : Segment quarter 47 288 320 4913 :=
  Segment.checked 288 320 4913 [
    ⟨0, []⟩, ⟨23, []⟩,
    ⟨38, [⟨0,36⟩]⟩, ⟨48, [⟨0,54⟩]⟩,
    ⟨55, [⟨0,66⟩]⟩, ⟨61, [⟨0,77⟩]⟩,
    ⟨65, [⟨0,86⟩]⟩, ⟨68, [⟨0,94⟩]⟩,
    ⟨71, [⟨0,101⟩]⟩, ⟨72, [⟨0,108⟩]⟩,
    ⟨73, [⟨0,114⟩]⟩, ⟨73, [⟨0,120⟩]⟩,
    ⟨71, [⟨0,125⟩]⟩, ⟨69, [⟨8,130⟩]⟩,
    ⟨66, [⟨10,135⟩]⟩, ⟨63, [⟨11,140⟩]⟩,
    ⟨58, [⟨12,144⟩]⟩, ⟨52, [⟨13,148⟩]⟩,
    ⟨45, [⟨13,152⟩]⟩, ⟨34, [⟨13,156⟩]⟩,
    ⟨16, [⟨13,159⟩]⟩, ⟨0, [⟨12,162⟩]⟩,
    ⟨0, [⟨12,166⟩]⟩, ⟨0, [⟨12,168⟩]⟩,
    ⟨0, [⟨13,171⟩]⟩, ⟨0, [⟨13,173⟩]⟩,
    ⟨0, [⟨15,176⟩]⟩, ⟨0, [⟨16,178⟩]⟩,
    ⟨0, [⟨18,179⟩]⟩, ⟨0, [⟨21,181⟩]⟩,
    ⟨0, [⟨23,183⟩]⟩,
    ⟨0, [⟨26,184⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_320 : Segment quarter 47 320 352 1751 :=
  Segment.checked 320 352 1751 [
    ⟨0, [⟨29,185⟩]⟩, ⟨0, [⟨33,186⟩]⟩,
    ⟨0, [⟨37,187⟩]⟩, ⟨0, [⟨41,187⟩]⟩,
    ⟨0, [⟨45,187⟩]⟩, ⟨0, [⟨50,187⟩]⟩,
    ⟨0, [⟨55,186⟩]⟩, ⟨0, [⟨60,185⟩]⟩,
    ⟨0, [⟨66,184⟩]⟩, ⟨0, [⟨72,182⟩]⟩,
    ⟨0, [⟨78,180⟩]⟩, ⟨0, [⟨85,177⟩]⟩,
    ⟨0, [⟨94,173⟩]⟩, ⟨0, [⟨103,168⟩]⟩,
    ⟨0, [⟨115,160⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_352 : Segment quarter 47 352 384 0 :=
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
theorem segment047_384 : Segment quarter 47 384 416 8950 :=
  Segment.checked 384 416 8950 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,64⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨92, [⟨0,105⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨117, [⟨0,135⟩]⟩, ⟨128, [⟨0,147⟩]⟩,
    ⟨138, [⟨0,159⟩]⟩, ⟨147, [⟨0,170⟩]⟩,
    ⟨155, [⟨0,180⟩]⟩, ⟨163, [⟨0,190⟩]⟩,
    ⟨170, [⟨0,199⟩]⟩, ⟨177, [⟨0,207⟩]⟩,
    ⟨184, [⟨0,216⟩]⟩, ⟨190, [⟨0,224⟩]⟩,
    ⟨196, [⟨0,232⟩]⟩, ⟨201, [⟨0,239⟩]⟩,
    ⟨206, [⟨0,247⟩]⟩, ⟨211, [⟨0,254⟩]⟩,
    ⟨216, [⟨0,261⟩]⟩, ⟨220, [⟨0,268⟩]⟩,
    ⟨224, [⟨0,274⟩]⟩, ⟨228, [⟨0,281⟩]⟩,
    ⟨231, [⟨0,287⟩]⟩,
    ⟨234, [⟨0,293⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_416 : Segment quarter 47 416 448 19819 :=
  Segment.checked 416 448 19819 [
    ⟨237, [⟨0,299⟩]⟩, ⟨240, [⟨0,305⟩]⟩,
    ⟨243, [⟨0,311⟩]⟩, ⟨245, [⟨0,316⟩]⟩,
    ⟨247, [⟨0,322⟩]⟩, ⟨249, [⟨0,327⟩]⟩,
    ⟨250, [⟨0,333⟩]⟩, ⟨252, [⟨0,338⟩]⟩,
    ⟨253, [⟨0,343⟩]⟩, ⟨254, [⟨0,348⟩]⟩,
    ⟨254, [⟨0,353⟩]⟩, ⟨255, [⟨0,358⟩]⟩,
    ⟨255, [⟨0,363⟩]⟩, ⟨255, [⟨0,367⟩]⟩,
    ⟨254, [⟨0,372⟩]⟩, ⟨254, [⟨0,376⟩]⟩,
    ⟨253, [⟨0,381⟩]⟩, ⟨252, [⟨0,385⟩]⟩,
    ⟨251, [⟨0,390⟩]⟩, ⟨249, [⟨0,394⟩]⟩,
    ⟨248, [⟨0,398⟩]⟩, ⟨246, [⟨0,402⟩]⟩,
    ⟨244, [⟨0,406⟩]⟩, ⟨242, [⟨0,410⟩]⟩,
    ⟨239, [⟨0,413⟩]⟩, ⟨237, [⟨0,417⟩]⟩,
    ⟨234, [⟨0,421⟩]⟩, ⟨231, [⟨0,424⟩]⟩,
    ⟨228, [⟨0,428⟩]⟩, ⟨225, [⟨0,431⟩]⟩,
    ⟨221, [⟨0,435⟩]⟩,
    ⟨218, [⟨0,438⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_448 : Segment quarter 47 448 480 19268 :=
  Segment.checked 448 480 19268 [
    ⟨214, [⟨0,441⟩]⟩, ⟨210, [⟨0,444⟩]⟩,
    ⟨206, [⟨0,447⟩]⟩, ⟨202, [⟨0,450⟩]⟩,
    ⟨197, [⟨0,453⟩]⟩, ⟨193, [⟨0,456⟩]⟩,
    ⟨188, [⟨0,458⟩]⟩, ⟨183, [⟨0,461⟩]⟩,
    ⟨178, [⟨0,464⟩]⟩, ⟨173, [⟨0,466⟩]⟩,
    ⟨168, [⟨0,468⟩]⟩, ⟨162, [⟨0,471⟩]⟩,
    ⟨157, [⟨0,473⟩]⟩, ⟨151, [⟨0,475⟩]⟩,
    ⟨145, [⟨0,477⟩]⟩, ⟨139, [⟨0,479⟩]⟩,
    ⟨133, [⟨0,481⟩]⟩, ⟨127, [⟨0,483⟩]⟩,
    ⟨121, [⟨0,485⟩]⟩, ⟨114, [⟨0,487⟩]⟩,
    ⟨108, [⟨0,488⟩]⟩, ⟨101, [⟨0,490⟩]⟩,
    ⟨94, [⟨0,491⟩]⟩, ⟨87, [⟨0,493⟩]⟩,
    ⟨79, [⟨6,494⟩]⟩, ⟨72, [⟨12,495⟩]⟩,
    ⟨64, [⟨15,496⟩]⟩, ⟨55, [⟨16,497⟩]⟩,
    ⟨47, [⟨17,498⟩]⟩, ⟨37, [⟨18,499⟩]⟩,
    ⟨24, [⟨19,500⟩]⟩,
    ⟨0, [⟨19,501⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment047_480 : Segment quarter 47 480 512 16760 :=
  Segment.checked 480 512 16760 [
    ⟨0, [⟨20,502⟩]⟩, ⟨0, [⟨20,502⟩]⟩,
    ⟨0, [⟨22,503⟩]⟩, ⟨0, [⟨23,503⟩]⟩,
    ⟨0, [⟨25,503⟩]⟩, ⟨0, [⟨27,504⟩]⟩,
    ⟨0, [⟨29,504⟩]⟩, ⟨0, [⟨32,504⟩]⟩,
    ⟨0, [⟨36,504⟩]⟩, ⟨0, [⟨39,504⟩]⟩,
    ⟨0, [⟨44,504⟩]⟩, ⟨0, [⟨48,503⟩]⟩,
    ⟨0, [⟨53,503⟩]⟩, ⟨0, [⟨58,503⟩]⟩,
    ⟨22, [⟨63,502⟩]⟩, ⟨34, [⟨67,501⟩]⟩,
    ⟨45, [⟨0,17⟩, ⟨72,501⟩]⟩, ⟨54, [⟨0,30⟩, ⟨76,500⟩]⟩,
    ⟨63, [⟨0,39⟩, ⟨80,499⟩]⟩, ⟨71, [⟨0,47⟩, ⟨84,498⟩]⟩,
    ⟨79, [⟨0,54⟩, ⟨87,497⟩]⟩, ⟨86, [⟨0,61⟩, ⟨89,496⟩]⟩,
    ⟨94, [⟨0,69⟩, ⟨89,495⟩]⟩, ⟨101, [⟨0,79⟩, ⟨87,96⟩, ⟨96,494⟩]⟩,
    ⟨108, [⟨0,84⟩, ⟨84,96⟩, ⟨96,493⟩]⟩, ⟨115, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,144⟩, ⟨144,490⟩]⟩, ⟨129, [⟨0,96⟩, ⟨96,144⟩, ⟨144,489⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,144⟩, ⟨144,487⟩]⟩, ⟨142, [⟨0,96⟩, ⟨96,144⟩, ⟨144,486⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,144⟩, ⟨144,484⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,144⟩, ⟨144,482⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row047 : Segment quarter 47 0 512 147761 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment047_000 segment047_032) (Segment.join segment047_064 segment047_096)) (Segment.join (Segment.join segment047_128 segment047_160) (Segment.join segment047_192 segment047_224))) (Segment.join (Segment.join (Segment.join segment047_256 segment047_288) (Segment.join segment047_320 segment047_352)) (Segment.join (Segment.join segment047_384 segment047_416) (Segment.join segment047_448 segment047_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(40:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+40
  have hk0 : 40 ≤ k := by dsimp [k]; omega
  have hk1 : k < 48 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row040,by decide⟩
    · exact ⟨_,row041,by decide⟩
    · exact ⟨_,row042,by decide⟩
    · exact ⟨_,row043,by decide⟩
    · exact ⟨_,row044,by decide⟩
    · exact ⟨_,row045,by decide⟩
    · exact ⟨_,row046,by decide⟩
    · exact ⟨_,row047,by decide⟩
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

