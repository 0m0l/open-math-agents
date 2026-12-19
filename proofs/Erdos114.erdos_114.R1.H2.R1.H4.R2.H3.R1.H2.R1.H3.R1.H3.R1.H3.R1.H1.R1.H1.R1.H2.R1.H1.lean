import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean (LTS 9157994). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)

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
theorem segment032_000 : Segment quarter 32 0 32 21195 :=
  Segment.checked 0 32 21195 [
    ⟨112, [⟨0,96⟩, ⟨96,496⟩]⟩, ⟨119, [⟨0,96⟩, ⟨96,495⟩]⟩,
    ⟨126, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩,
    ⟨139, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩, ⟨169, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩,
    ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩, ⟨180, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩,
    ⟨186, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩, ⟨191, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨196, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨201, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨206, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨211, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨216, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨225, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨229, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨233, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨241, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨245, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨252, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,425⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,421⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_032 : Segment quarter 32 32 64 20042 :=
  Segment.checked 32 64 20042 [
    ⟨266, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,414⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,411⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨275, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,400⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,396⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,392⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,388⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,384⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,380⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,376⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,372⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,367⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,359⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,350⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨277, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨275, [⟨0,324⟩, ⟨324,331⟩]⟩,
    ⟨273, [⟨0,326⟩]⟩, ⟨271, [⟨0,321⟩]⟩,
    ⟨269, [⟨0,316⟩]⟩, ⟨266, [⟨0,311⟩]⟩,
    ⟨263, [⟨0,306⟩]⟩, ⟨260, [⟨0,301⟩]⟩,
    ⟨257, [⟨0,296⟩]⟩, ⟨254, [⟨0,290⟩]⟩,
    ⟨250, [⟨0,285⟩]⟩,
    ⟨246, [⟨0,279⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_064 : Segment quarter 32 64 96 8618 :=
  Segment.checked 64 96 8618 [
    ⟨242, [⟨0,273⟩]⟩, ⟨238, [⟨0,268⟩]⟩,
    ⟨234, [⟨0,262⟩]⟩, ⟨229, [⟨0,256⟩]⟩,
    ⟨224, [⟨0,250⟩]⟩, ⟨219, [⟨0,243⟩]⟩,
    ⟨213, [⟨0,237⟩]⟩, ⟨208, [⟨0,230⟩]⟩,
    ⟨202, [⟨0,223⟩]⟩, ⟨196, [⟨0,216⟩]⟩,
    ⟨189, [⟨0,209⟩]⟩, ⟨182, [⟨0,202⟩]⟩,
    ⟨175, [⟨0,194⟩]⟩, ⟨168, [⟨0,186⟩]⟩,
    ⟨160, [⟨0,177⟩]⟩, ⟨152, [⟨0,168⟩]⟩,
    ⟨143, [⟨0,159⟩]⟩, ⟨134, [⟨0,149⟩]⟩,
    ⟨124, [⟨0,138⟩]⟩, ⟨113, [⟨0,126⟩]⟩,
    ⟨101, [⟨0,113⟩]⟩, ⟨88, [⟨0,99⟩]⟩,
    ⟨72, [⟨0,82⟩]⟩, ⟨53, [⟨0,59⟩]⟩,
    ⟨20, [⟨0,20⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_096 : Segment quarter 32 96 128 6132 :=
  Segment.checked 96 128 6132 [
    ⟨0, []⟩, ⟨0, [⟨221,269⟩]⟩,
    ⟨0, [⟨209,279⟩]⟩, ⟨0, [⟨199,286⟩]⟩,
    ⟨0, [⟨190,292⟩]⟩, ⟨0, [⟨183,297⟩]⟩,
    ⟨0, [⟨176,302⟩]⟩, ⟨0, [⟨169,306⟩]⟩,
    ⟨0, [⟨163,310⟩]⟩, ⟨0, [⟨156,313⟩]⟩,
    ⟨0, [⟨151,316⟩]⟩, ⟨0, [⟨145,319⟩]⟩,
    ⟨0, [⟨139,321⟩]⟩, ⟨0, [⟨134,324⟩]⟩,
    ⟨0, [⟨129,326⟩]⟩, ⟨0, [⟨124,328⟩]⟩,
    ⟨0, [⟨119,330⟩]⟩, ⟨0, [⟨114,331⟩]⟩,
    ⟨0, [⟨109,333⟩]⟩, ⟨0, [⟨104,334⟩]⟩,
    ⟨0, [⟨100,335⟩]⟩, ⟨0, [⟨95,336⟩]⟩,
    ⟨0, [⟨91,337⟩]⟩, ⟨0, [⟨86,338⟩]⟩,
    ⟨0, [⟨82,339⟩]⟩, ⟨0, [⟨78,339⟩]⟩,
    ⟨0, [⟨74,340⟩]⟩, ⟨0, [⟨70,340⟩]⟩,
    ⟨0, [⟨66,341⟩]⟩, ⟨0, [⟨62,341⟩]⟩,
    ⟨0, [⟨58,341⟩]⟩,
    ⟨0, [⟨55,340⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_128 : Segment quarter 32 128 160 10410 :=
  Segment.checked 128 160 10410 [
    ⟨0, [⟨51,340⟩]⟩, ⟨0, [⟨48,340⟩]⟩,
    ⟨0, [⟨44,339⟩]⟩, ⟨0, [⟨41,339⟩]⟩,
    ⟨0, [⟨38,338⟩]⟩, ⟨0, [⟨35,337⟩]⟩,
    ⟨0, [⟨32,336⟩]⟩, ⟨0, [⟨29,335⟩]⟩,
    ⟨0, [⟨26,334⟩]⟩, ⟨0, [⟨24,333⟩]⟩,
    ⟨0, [⟨21,331⟩]⟩, ⟨0, [⟨19,330⟩]⟩,
    ⟨0, [⟨17,328⟩]⟩, ⟨0, [⟨15,327⟩]⟩,
    ⟨0, [⟨13,325⟩]⟩, ⟨0, [⟨11,323⟩]⟩,
    ⟨0, [⟨10,321⟩]⟩, ⟨0, [⟨9,319⟩]⟩,
    ⟨0, [⟨9,317⟩]⟩, ⟨0, [⟨8,314⟩]⟩,
    ⟨0, [⟨8,312⟩]⟩, ⟨0, [⟨8,309⟩]⟩,
    ⟨31, [⟨8,307⟩]⟩, ⟨50, [⟨8,304⟩]⟩,
    ⟨63, [⟨8,301⟩]⟩, ⟨73, [⟨7,298⟩]⟩,
    ⟨82, [⟨6,295⟩]⟩, ⟨90, [⟨4,292⟩]⟩,
    ⟨97, [⟨0,288⟩]⟩, ⟨103, [⟨0,285⟩]⟩,
    ⟨109, [⟨0,281⟩]⟩,
    ⟨114, [⟨0,277⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_160 : Segment quarter 32 160 192 9471 :=
  Segment.checked 160 192 9471 [
    ⟨118, [⟨0,274⟩]⟩, ⟨122, [⟨0,270⟩]⟩,
    ⟨126, [⟨0,266⟩]⟩, ⟨129, [⟨0,261⟩]⟩,
    ⟨132, [⟨0,257⟩]⟩, ⟨135, [⟨0,253⟩]⟩,
    ⟨137, [⟨0,248⟩]⟩, ⟨139, [⟨0,243⟩]⟩,
    ⟨140, [⟨0,238⟩]⟩, ⟨141, [⟨0,233⟩]⟩,
    ⟨142, [⟨0,228⟩]⟩, ⟨142, [⟨0,223⟩]⟩,
    ⟨142, [⟨0,217⟩]⟩, ⟨141, [⟨0,211⟩]⟩,
    ⟨140, [⟨0,205⟩]⟩, ⟨139, [⟨0,199⟩]⟩,
    ⟨137, [⟨0,193⟩]⟩, ⟨134, [⟨0,186⟩]⟩,
    ⟨131, [⟨0,179⟩]⟩, ⟨128, [⟨0,172⟩]⟩,
    ⟨124, [⟨0,164⟩]⟩, ⟨120, [⟨0,156⟩]⟩,
    ⟨115, [⟨0,147⟩]⟩, ⟨110, [⟨0,138⟩]⟩,
    ⟨104, [⟨0,129⟩]⟩, ⟨97, [⟨0,118⟩]⟩,
    ⟨89, [⟨0,107⟩]⟩, ⟨79, [⟨0,94⟩]⟩,
    ⟨68, [⟨0,79⟩]⟩, ⟨54, [⟨0,61⟩]⟩,
    ⟨33, [⟨0,34⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_192 : Segment quarter 32 192 224 0 :=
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
theorem segment032_224 : Segment quarter 32 224 256 0 :=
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
theorem segment032_256 : Segment quarter 32 256 288 0 :=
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
theorem segment032_288 : Segment quarter 32 288 320 4801 :=
  Segment.checked 288 320 4801 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨26, [⟨0,13⟩]⟩,
    ⟨42, [⟨0,44⟩]⟩, ⟨53, [⟨0,60⟩]⟩,
    ⟨61, [⟨0,73⟩]⟩, ⟨67, [⟨0,84⟩]⟩,
    ⟨73, [⟨0,93⟩]⟩, ⟨77, [⟨0,102⟩]⟩,
    ⟨80, [⟨0,110⟩]⟩, ⟨83, [⟨0,117⟩]⟩,
    ⟨85, [⟨0,124⟩]⟩, ⟨86, [⟨0,130⟩]⟩,
    ⟨87, [⟨0,136⟩]⟩, ⟨86, [⟨0,142⟩]⟩,
    ⟨85, [⟨0,147⟩]⟩, ⟨83, [⟨0,152⟩]⟩,
    ⟨81, [⟨0,157⟩]⟩, ⟨78, [⟨3,162⟩]⟩,
    ⟨74, [⟨7,166⟩]⟩, ⟨69, [⟨9,171⟩]⟩,
    ⟨64, [⟨10,175⟩]⟩, ⟨57, [⟨11,178⟩]⟩,
    ⟨48, [⟨11,182⟩]⟩, ⟨37, [⟨11,186⟩]⟩,
    ⟨18, [⟨11,189⟩]⟩,
    ⟨0, [⟨11,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_320 : Segment quarter 32 320 352 4727 :=
  Segment.checked 320 352 4727 [
    ⟨0, [⟨11,195⟩]⟩, ⟨0, [⟨11,198⟩]⟩,
    ⟨0, [⟨11,200⟩]⟩, ⟨0, [⟨12,203⟩]⟩,
    ⟨0, [⟨13,205⟩]⟩, ⟨0, [⟨15,207⟩]⟩,
    ⟨0, [⟨17,209⟩]⟩, ⟨0, [⟨19,211⟩]⟩,
    ⟨0, [⟨21,213⟩]⟩, ⟨0, [⟨24,214⟩]⟩,
    ⟨0, [⟨27,215⟩]⟩, ⟨0, [⟨30,216⟩]⟩,
    ⟨0, [⟨33,217⟩]⟩, ⟨0, [⟨37,218⟩]⟩,
    ⟨0, [⟨41,219⟩]⟩, ⟨0, [⟨45,219⟩]⟩,
    ⟨0, [⟨49,220⟩]⟩, ⟨0, [⟨53,219⟩]⟩,
    ⟨0, [⟨58,219⟩]⟩, ⟨0, [⟨63,218⟩]⟩,
    ⟨0, [⟨68,217⟩]⟩, ⟨0, [⟨73,216⟩]⟩,
    ⟨0, [⟨79,215⟩]⟩, ⟨0, [⟨85,213⟩]⟩,
    ⟨0, [⟨91,210⟩]⟩, ⟨0, [⟨98,207⟩]⟩,
    ⟨0, [⟨106,204⟩]⟩, ⟨0, [⟨115,199⟩]⟩,
    ⟨0, [⟨125,193⟩]⟩, ⟨0, [⟨137,185⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_352 : Segment quarter 32 352 384 0 :=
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
theorem segment032_384 : Segment quarter 32 384 416 5925 :=
  Segment.checked 384 416 5925 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,63⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨92, [⟨0,105⟩]⟩, ⟨105, [⟨0,120⟩]⟩,
    ⟨117, [⟨0,134⟩]⟩, ⟨128, [⟨0,147⟩]⟩,
    ⟨138, [⟨0,158⟩]⟩, ⟨147, [⟨0,169⟩]⟩,
    ⟨155, [⟨0,179⟩]⟩, ⟨163, [⟨0,188⟩]⟩,
    ⟨171, [⟨0,198⟩]⟩, ⟨178, [⟨0,206⟩]⟩,
    ⟨185, [⟨0,215⟩]⟩, ⟨191, [⟨0,223⟩]⟩,
    ⟨197, [⟨0,230⟩]⟩, ⟨203, [⟨0,238⟩]⟩,
    ⟨208, [⟨0,245⟩]⟩,
    ⟨213, [⟨0,252⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_416 : Segment quarter 32 416 448 19027 :=
  Segment.checked 416 448 19027 [
    ⟨218, [⟨0,259⟩]⟩, ⟨222, [⟨0,266⟩]⟩,
    ⟨226, [⟨0,273⟩]⟩, ⟨230, [⟨0,279⟩]⟩,
    ⟨234, [⟨0,285⟩]⟩, ⟨237, [⟨0,291⟩]⟩,
    ⟨241, [⟨0,297⟩]⟩, ⟨244, [⟨0,303⟩]⟩,
    ⟨246, [⟨0,309⟩]⟩, ⟨249, [⟨0,315⟩]⟩,
    ⟨251, [⟨0,320⟩]⟩, ⟨253, [⟨0,326⟩]⟩,
    ⟨255, [⟨0,331⟩]⟩, ⟨257, [⟨0,336⟩]⟩,
    ⟨258, [⟨0,341⟩]⟩, ⟨259, [⟨0,346⟩]⟩,
    ⟨260, [⟨0,351⟩]⟩, ⟨261, [⟨0,356⟩]⟩,
    ⟨261, [⟨0,361⟩]⟩, ⟨261, [⟨0,366⟩]⟩,
    ⟨261, [⟨0,370⟩]⟩, ⟨261, [⟨0,375⟩]⟩,
    ⟨260, [⟨0,379⟩]⟩, ⟨260, [⟨0,384⟩]⟩,
    ⟨259, [⟨0,388⟩]⟩, ⟨257, [⟨0,392⟩]⟩,
    ⟨256, [⟨0,396⟩]⟩, ⟨254, [⟨0,401⟩]⟩,
    ⟨253, [⟨0,405⟩]⟩, ⟨251, [⟨0,408⟩]⟩,
    ⟨249, [⟨0,412⟩]⟩,
    ⟨246, [⟨0,416⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_448 : Segment quarter 32 448 480 20582 :=
  Segment.checked 448 480 20582 [
    ⟨244, [⟨0,420⟩]⟩, ⟨241, [⟨0,423⟩]⟩,
    ⟨239, [⟨0,427⟩]⟩, ⟨236, [⟨0,430⟩]⟩,
    ⟨232, [⟨0,434⟩]⟩, ⟨229, [⟨0,437⟩]⟩,
    ⟨226, [⟨0,440⟩]⟩, ⟨222, [⟨0,444⟩]⟩,
    ⟨218, [⟨0,447⟩]⟩, ⟨214, [⟨0,450⟩]⟩,
    ⟨210, [⟨0,453⟩]⟩, ⟨206, [⟨0,455⟩]⟩,
    ⟨201, [⟨0,458⟩]⟩, ⟨197, [⟨0,461⟩]⟩,
    ⟨192, [⟨0,464⟩]⟩, ⟨187, [⟨0,466⟩]⟩,
    ⟨182, [⟨0,469⟩]⟩, ⟨177, [⟨0,471⟩]⟩,
    ⟨172, [⟨0,473⟩]⟩, ⟨166, [⟨0,476⟩]⟩,
    ⟨161, [⟨0,478⟩]⟩, ⟨155, [⟨0,480⟩]⟩,
    ⟨150, [⟨0,482⟩]⟩, ⟨144, [⟨0,484⟩]⟩,
    ⟨138, [⟨0,486⟩]⟩, ⟨132, [⟨0,488⟩]⟩,
    ⟨125, [⟨0,489⟩]⟩, ⟨119, [⟨0,491⟩]⟩,
    ⟨113, [⟨0,493⟩]⟩, ⟨106, [⟨0,494⟩]⟩,
    ⟨99, [⟨0,496⟩]⟩,
    ⟨93, [⟨0,497⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment032_480 : Segment quarter 32 480 512 16456 :=
  Segment.checked 480 512 16456 [
    ⟨86, [⟨0,498⟩]⟩, ⟨79, [⟨0,499⟩]⟩,
    ⟨72, [⟨12,501⟩]⟩, ⟨64, [⟨18,502⟩]⟩,
    ⟨57, [⟨21,503⟩]⟩, ⟨49, [⟨22,503⟩]⟩,
    ⟨40, [⟨24,504⟩]⟩, ⟨31, [⟨24,505⟩]⟩,
    ⟨20, [⟨25,506⟩]⟩, ⟨0, [⟨26,506⟩]⟩,
    ⟨0, [⟨27,507⟩]⟩, ⟨0, [⟨28,507⟩]⟩,
    ⟨0, [⟨30,507⟩]⟩, ⟨0, [⟨32,508⟩]⟩,
    ⟨0, [⟨35,508⟩]⟩, ⟨0, [⟨37,508⟩]⟩,
    ⟨0, [⟨41,508⟩]⟩, ⟨0, [⟨44,508⟩]⟩,
    ⟨0, [⟨48,507⟩]⟩, ⟨0, [⟨52,507⟩]⟩,
    ⟨18, [⟨56,507⟩]⟩, ⟨29, [⟨60,506⟩]⟩,
    ⟨38, [⟨64,506⟩]⟩, ⟨47, [⟨67,505⟩]⟩,
    ⟨55, [⟨0,21⟩, ⟨70,504⟩]⟩, ⟨63, [⟨0,31⟩, ⟨73,504⟩]⟩,
    ⟨70, [⟨0,40⟩, ⟨74,503⟩]⟩, ⟨78, [⟨0,49⟩, ⟨74,502⟩]⟩,
    ⟨85, [⟨0,58⟩, ⟨73,501⟩]⟩, ⟨92, [⟨0,48⟩, ⟨48,72⟩, ⟨72,96⟩, ⟨96,500⟩]⟩,
    ⟨99, [⟨0,72⟩, ⟨72,96⟩, ⟨96,499⟩]⟩,
    ⟨106, [⟨0,48⟩, ⟨48,96⟩, ⟨96,497⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row032 : Segment quarter 32 0 512 147386 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment032_000 segment032_032) (Segment.join segment032_064 segment032_096)) (Segment.join (Segment.join segment032_128 segment032_160) (Segment.join segment032_192 segment032_224))) (Segment.join (Segment.join (Segment.join segment032_256 segment032_288) (Segment.join segment032_320 segment032_352)) (Segment.join (Segment.join segment032_384 segment032_416) (Segment.join segment032_448 segment032_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_000 : Segment quarter 33 0 32 21232 :=
  Segment.checked 0 32 21232 [
    ⟨116, [⟨0,96⟩, ⟨96,495⟩]⟩, ⟨122, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,384⟩, ⟨384,492⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩,
    ⟨142, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩, ⟨160, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩,
    ⟨166, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩, ⟨172, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩,
    ⟨177, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩, ⟨183, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩,
    ⟨188, [⟨0,192⟩, ⟨192,474⟩]⟩, ⟨194, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨199, [⟨0,192⟩, ⟨192,469⟩]⟩, ⟨204, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨209, [⟨0,192⟩, ⟨192,464⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨218, [⟨0,192⟩, ⟨192,459⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨227, [⟨0,192⟩, ⟨192,454⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,451⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,448⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,445⟩]⟩,
    ⟨243, [⟨0,192⟩, ⟨192,442⟩]⟩, ⟨247, [⟨0,192⟩, ⟨192,439⟩]⟩,
    ⟨250, [⟨0,192⟩, ⟨192,436⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,433⟩]⟩,
    ⟨257, [⟨0,192⟩, ⟨192,430⟩]⟩, ⟨260, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,420⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_032 : Segment quarter 33 32 64 19966 :=
  Segment.checked 32 64 19966 [
    ⟨268, [⟨0,192⟩, ⟨192,416⟩]⟩, ⟨270, [⟨0,192⟩, ⟨192,412⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,409⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,405⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,398⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,394⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,390⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,386⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,382⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,378⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,374⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,369⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,365⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,361⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,343⟩]⟩, ⟨278, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨276, [⟨0,324⟩, ⟨324,333⟩]⟩, ⟨274, [⟨0,324⟩, ⟨324,329⟩]⟩,
    ⟨272, [⟨0,324⟩]⟩, ⟨270, [⟨0,319⟩]⟩,
    ⟨268, [⟨0,314⟩]⟩, ⟨265, [⟨0,309⟩]⟩,
    ⟨262, [⟨0,304⟩]⟩, ⟨259, [⟨0,298⟩]⟩,
    ⟨256, [⟨0,293⟩]⟩, ⟨252, [⟨0,288⟩]⟩,
    ⟨249, [⟨0,282⟩]⟩,
    ⟨245, [⟨0,276⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_064 : Segment quarter 33 64 96 8390 :=
  Segment.checked 64 96 8390 [
    ⟨241, [⟨0,271⟩]⟩, ⟨236, [⟨0,265⟩]⟩,
    ⟨232, [⟨0,259⟩]⟩, ⟨227, [⟨0,253⟩]⟩,
    ⟨222, [⟨0,247⟩]⟩, ⟨217, [⟨0,240⟩]⟩,
    ⟨211, [⟨0,234⟩]⟩, ⟨205, [⟨0,227⟩]⟩,
    ⟨199, [⟨0,220⟩]⟩, ⟨193, [⟨0,213⟩]⟩,
    ⟨186, [⟨0,206⟩]⟩, ⟨179, [⟨0,198⟩]⟩,
    ⟨172, [⟨0,190⟩]⟩, ⟨165, [⟨0,182⟩]⟩,
    ⟨157, [⟨0,174⟩]⟩, ⟨148, [⟨0,164⟩]⟩,
    ⟨139, [⟨0,155⟩]⟩, ⟨130, [⟨0,145⟩]⟩,
    ⟨119, [⟨0,133⟩]⟩, ⟨108, [⟨0,121⟩]⟩,
    ⟨96, [⟨0,108⟩]⟩, ⟨82, [⟨0,92⟩]⟩,
    ⟨65, [⟨0,73⟩]⟩, ⟨43, [⟨0,48⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_096 : Segment quarter 33 96 128 6425 :=
  Segment.checked 96 128 6425 [
    ⟨0, [⟨222,270⟩]⟩, ⟨0, [⟨210,280⟩]⟩,
    ⟨0, [⟨200,287⟩]⟩, ⟨0, [⟨192,293⟩]⟩,
    ⟨0, [⟨184,298⟩]⟩, ⟨0, [⟨177,303⟩]⟩,
    ⟨0, [⟨170,307⟩]⟩, ⟨0, [⟨164,311⟩]⟩,
    ⟨0, [⟨158,314⟩]⟩, ⟨0, [⟨152,317⟩]⟩,
    ⟨0, [⟨146,320⟩]⟩, ⟨0, [⟨141,322⟩]⟩,
    ⟨0, [⟨135,325⟩]⟩, ⟨0, [⟨130,327⟩]⟩,
    ⟨0, [⟨125,329⟩]⟩, ⟨0, [⟨120,331⟩]⟩,
    ⟨0, [⟨115,332⟩]⟩, ⟨0, [⟨110,334⟩]⟩,
    ⟨0, [⟨105,335⟩]⟩, ⟨0, [⟨101,337⟩]⟩,
    ⟨0, [⟨96,338⟩]⟩, ⟨0, [⟨92,339⟩]⟩,
    ⟨0, [⟨88,340⟩]⟩, ⟨0, [⟨83,340⟩]⟩,
    ⟨0, [⟨79,341⟩]⟩, ⟨0, [⟨75,341⟩]⟩,
    ⟨0, [⟨71,342⟩]⟩, ⟨0, [⟨67,342⟩]⟩,
    ⟨0, [⟨63,342⟩]⟩, ⟨0, [⟨59,342⟩]⟩,
    ⟨0, [⟨56,342⟩]⟩,
    ⟨0, [⟨52,342⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_128 : Segment quarter 33 128 160 10535 :=
  Segment.checked 128 160 10535 [
    ⟨0, [⟨49,341⟩]⟩, ⟨0, [⟨45,341⟩]⟩,
    ⟨0, [⟨42,340⟩]⟩, ⟨0, [⟨39,340⟩]⟩,
    ⟨0, [⟨36,339⟩]⟩, ⟨0, [⟨33,338⟩]⟩,
    ⟨0, [⟨30,337⟩]⟩, ⟨0, [⟨27,336⟩]⟩,
    ⟨0, [⟨24,335⟩]⟩, ⟨0, [⟨22,333⟩]⟩,
    ⟨0, [⟨20,332⟩]⟩, ⟨0, [⟨17,330⟩]⟩,
    ⟨0, [⟨15,329⟩]⟩, ⟨0, [⟨14,327⟩]⟩,
    ⟨0, [⟨12,325⟩]⟩, ⟨0, [⟨11,323⟩]⟩,
    ⟨0, [⟨9,321⟩]⟩, ⟨0, [⟨9,319⟩]⟩,
    ⟨0, [⟨8,317⟩]⟩, ⟨0, [⟨8,314⟩]⟩,
    ⟨0, [⟨8,312⟩]⟩, ⟨21, [⟨8,309⟩]⟩,
    ⟨44, [⟨8,306⟩]⟩, ⟨59, [⟨8,304⟩]⟩,
    ⟨70, [⟨7,301⟩]⟩, ⟨80, [⟨7,298⟩]⟩,
    ⟨88, [⟨5,294⟩]⟩, ⟨95, [⟨0,291⟩]⟩,
    ⟨101, [⟨0,288⟩]⟩, ⟨107, [⟨0,284⟩]⟩,
    ⟨113, [⟨0,280⟩]⟩,
    ⟨117, [⟨0,277⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_160 : Segment quarter 33 160 192 9348 :=
  Segment.checked 160 192 9348 [
    ⟨122, [⟨0,273⟩]⟩, ⟨125, [⟨0,269⟩]⟩,
    ⟨129, [⟨0,265⟩]⟩, ⟨132, [⟨0,260⟩]⟩,
    ⟨134, [⟨0,256⟩]⟩, ⟨137, [⟨0,251⟩]⟩,
    ⟨139, [⟨0,247⟩]⟩, ⟨140, [⟨0,242⟩]⟩,
    ⟨141, [⟨0,237⟩]⟩, ⟨142, [⟨0,232⟩]⟩,
    ⟨143, [⟨0,226⟩]⟩, ⟨143, [⟨0,221⟩]⟩,
    ⟨142, [⟨0,215⟩]⟩, ⟨141, [⟨0,209⟩]⟩,
    ⟨140, [⟨0,203⟩]⟩, ⟨139, [⟨0,197⟩]⟩,
    ⟨136, [⟨0,190⟩]⟩, ⟨134, [⟨0,184⟩]⟩,
    ⟨131, [⟨0,176⟩]⟩, ⟨127, [⟨0,169⟩]⟩,
    ⟨123, [⟨0,161⟩]⟩, ⟨119, [⟨0,153⟩]⟩,
    ⟨114, [⟨0,144⟩]⟩, ⟨108, [⟨0,135⟩]⟩,
    ⟨101, [⟨0,125⟩]⟩, ⟨94, [⟨0,114⟩]⟩,
    ⟨85, [⟨0,102⟩]⟩, ⟨75, [⟨0,89⟩]⟩,
    ⟨63, [⟨0,73⟩]⟩, ⟨47, [⟨0,52⟩]⟩,
    ⟨18, [⟨0,14⟩]⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_192 : Segment quarter 33 192 224 0 :=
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
theorem segment033_224 : Segment quarter 33 224 256 0 :=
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
theorem segment033_256 : Segment quarter 33 256 288 0 :=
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
theorem segment033_288 : Segment quarter 33 288 320 4809 :=
  Segment.checked 288 320 4809 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨33, [⟨0,29⟩]⟩,
    ⟨46, [⟨0,51⟩]⟩, ⟨56, [⟨0,65⟩]⟩,
    ⟨63, [⟨0,77⟩]⟩, ⟨69, [⟨0,87⟩]⟩,
    ⟨74, [⟨0,96⟩]⟩, ⟨78, [⟨0,105⟩]⟩,
    ⟨81, [⟨0,112⟩]⟩, ⟨83, [⟨0,119⟩]⟩,
    ⟨85, [⟨0,126⟩]⟩, ⟨86, [⟨0,132⟩]⟩,
    ⟨86, [⟨0,138⟩]⟩, ⟨85, [⟨0,143⟩]⟩,
    ⟨83, [⟨0,149⟩]⟩, ⟨81, [⟨0,154⟩]⟩,
    ⟨78, [⟨0,158⟩]⟩, ⟨75, [⟨7,163⟩]⟩,
    ⟨71, [⟨9,167⟩]⟩, ⟨65, [⟨10,171⟩]⟩,
    ⟨59, [⟨11,175⟩]⟩, ⟨51, [⟨11,179⟩]⟩,
    ⟨41, [⟨11,183⟩]⟩, ⟨26, [⟨11,186⟩]⟩,
    ⟨0, [⟨11,189⟩]⟩,
    ⟨0, [⟨11,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_320 : Segment quarter 33 320 352 4510 :=
  Segment.checked 320 352 4510 [
    ⟨0, [⟨11,195⟩]⟩, ⟨0, [⟨11,198⟩]⟩,
    ⟨0, [⟨12,200⟩]⟩, ⟨0, [⟨13,202⟩]⟩,
    ⟨0, [⟨14,205⟩]⟩, ⟨0, [⟨16,207⟩]⟩,
    ⟨0, [⟨18,208⟩]⟩, ⟨0, [⟨20,210⟩]⟩,
    ⟨0, [⟨23,212⟩]⟩, ⟨0, [⟨26,213⟩]⟩,
    ⟨0, [⟨29,214⟩]⟩, ⟨0, [⟨32,215⟩]⟩,
    ⟨0, [⟨36,216⟩]⟩, ⟨0, [⟨40,217⟩]⟩,
    ⟨0, [⟨44,217⟩]⟩, ⟨0, [⟨48,217⟩]⟩,
    ⟨0, [⟨52,217⟩]⟩, ⟨0, [⟨57,217⟩]⟩,
    ⟨0, [⟨62,216⟩]⟩, ⟨0, [⟨67,215⟩]⟩,
    ⟨0, [⟨72,214⟩]⟩, ⟨0, [⟨78,213⟩]⟩,
    ⟨0, [⟨84,211⟩]⟩, ⟨0, [⟨90,209⟩]⟩,
    ⟨0, [⟨97,206⟩]⟩, ⟨0, [⟨105,202⟩]⟩,
    ⟨0, [⟨113,198⟩]⟩, ⟨0, [⟨123,192⟩]⟩,
    ⟨0, [⟨136,183⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_352 : Segment quarter 33 352 384 0 :=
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
theorem segment033_384 : Segment quarter 33 384 416 6107 :=
  Segment.checked 384 416 6107 [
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
    ⟨141, [⟨0,163⟩]⟩, ⟨150, [⟨0,173⟩]⟩,
    ⟨159, [⟨0,183⟩]⟩, ⟨166, [⟨0,192⟩]⟩,
    ⟨174, [⟨0,201⟩]⟩, ⟨181, [⟨0,210⟩]⟩,
    ⟨187, [⟨0,218⟩]⟩, ⟨193, [⟨0,226⟩]⟩,
    ⟨199, [⟨0,234⟩]⟩, ⟨205, [⟨0,241⟩]⟩,
    ⟨210, [⟨0,248⟩]⟩,
    ⟨215, [⟨0,255⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_416 : Segment quarter 33 416 448 19102 :=
  Segment.checked 416 448 19102 [
    ⟨219, [⟨0,262⟩]⟩, ⟨224, [⟨0,269⟩]⟩,
    ⟨228, [⟨0,275⟩]⟩, ⟨232, [⟨0,282⟩]⟩,
    ⟨235, [⟨0,288⟩]⟩, ⟨239, [⟨0,294⟩]⟩,
    ⟨242, [⟨0,300⟩]⟩, ⟨244, [⟨0,306⟩]⟩,
    ⟨247, [⟨0,311⟩]⟩, ⟨250, [⟨0,317⟩]⟩,
    ⟨252, [⟨0,323⟩]⟩, ⟨254, [⟨0,328⟩]⟩,
    ⟨255, [⟨0,333⟩]⟩, ⟨257, [⟨0,338⟩]⟩,
    ⟨258, [⟨0,344⟩]⟩, ⟨259, [⟨0,349⟩]⟩,
    ⟨260, [⟨0,354⟩]⟩, ⟨261, [⟨0,358⟩]⟩,
    ⟨261, [⟨0,363⟩]⟩, ⟨261, [⟨0,368⟩]⟩,
    ⟨261, [⟨0,372⟩]⟩, ⟨260, [⟨0,377⟩]⟩,
    ⟨260, [⟨0,381⟩]⟩, ⟨259, [⟨0,386⟩]⟩,
    ⟨258, [⟨0,390⟩]⟩, ⟨256, [⟨0,394⟩]⟩,
    ⟨255, [⟨0,398⟩]⟩, ⟨253, [⟨0,402⟩]⟩,
    ⟨251, [⟨0,406⟩]⟩, ⟨249, [⟨0,410⟩]⟩,
    ⟨247, [⟨0,414⟩]⟩,
    ⟨245, [⟨0,418⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_448 : Segment quarter 33 448 480 20521 :=
  Segment.checked 448 480 20521 [
    ⟨242, [⟨0,421⟩]⟩, ⟨240, [⟨0,425⟩]⟩,
    ⟨237, [⟨0,428⟩]⟩, ⟨234, [⟨0,432⟩]⟩,
    ⟨230, [⟨0,435⟩]⟩, ⟨227, [⟨0,438⟩]⟩,
    ⟨223, [⟨0,442⟩]⟩, ⟨220, [⟨0,445⟩]⟩,
    ⟨216, [⟨0,448⟩]⟩, ⟨212, [⟨0,451⟩]⟩,
    ⟨207, [⟨0,454⟩]⟩, ⟨203, [⟨0,457⟩]⟩,
    ⟨199, [⟨0,459⟩]⟩, ⟨194, [⟨0,462⟩]⟩,
    ⟨189, [⟨0,465⟩]⟩, ⟨184, [⟨0,467⟩]⟩,
    ⟨179, [⟨0,470⟩]⟩, ⟨174, [⟨0,472⟩]⟩,
    ⟨169, [⟨0,474⟩]⟩, ⟨163, [⟨0,477⟩]⟩,
    ⟨158, [⟨0,479⟩]⟩, ⟨152, [⟨0,481⟩]⟩,
    ⟨146, [⟨0,483⟩]⟩, ⟨140, [⟨0,485⟩]⟩,
    ⟨134, [⟨0,487⟩]⟩, ⟨128, [⟨0,488⟩]⟩,
    ⟨122, [⟨0,490⟩]⟩, ⟨115, [⟨0,492⟩]⟩,
    ⟨109, [⟨0,493⟩]⟩, ⟨102, [⟨0,495⟩]⟩,
    ⟨96, [⟨0,496⟩]⟩,
    ⟨89, [⟨0,497⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment033_480 : Segment quarter 33 480 512 16451 :=
  Segment.checked 480 512 16451 [
    ⟨82, [⟨0,499⟩]⟩, ⟨75, [⟨9,500⟩]⟩,
    ⟨67, [⟨16,501⟩]⟩, ⟨60, [⟨19,502⟩]⟩,
    ⟨52, [⟨21,503⟩]⟩, ⟨44, [⟨23,504⟩]⟩,
    ⟨35, [⟨24,504⟩]⟩, ⟨25, [⟨24,505⟩]⟩,
    ⟨10, [⟨25,506⟩]⟩, ⟨0, [⟨26,506⟩]⟩,
    ⟨0, [⟨27,507⟩]⟩, ⟨0, [⟨29,507⟩]⟩,
    ⟨0, [⟨31,507⟩]⟩, ⟨0, [⟨33,508⟩]⟩,
    ⟨0, [⟨36,508⟩]⟩, ⟨0, [⟨39,508⟩]⟩,
    ⟨0, [⟨42,508⟩]⟩, ⟨0, [⟨46,507⟩]⟩,
    ⟨0, [⟨50,507⟩]⟩, ⟨7, [⟨54,507⟩]⟩,
    ⟨23, [⟨58,506⟩]⟩, ⟨33, [⟨62,506⟩]⟩,
    ⟨42, [⟨66,505⟩]⟩, ⟨51, [⟨0,15⟩, ⟨69,505⟩]⟩,
    ⟨59, [⟨0,27⟩, ⟨72,504⟩]⟩, ⟨66, [⟨0,36⟩, ⟨74,503⟩]⟩,
    ⟨74, [⟨0,44⟩, ⟨75,502⟩]⟩, ⟨81, [⟨0,53⟩, ⟨75,501⟩]⟩,
    ⟨88, [⟨0,64⟩, ⟨73,96⟩, ⟨96,500⟩]⟩, ⟨95, [⟨0,72⟩, ⟨72,96⟩, ⟨96,499⟩]⟩,
    ⟨102, [⟨0,48⟩, ⟨48,96⟩, ⟨96,498⟩]⟩,
    ⟨109, [⟨0,48⟩, ⟨48,96⟩, ⟨96,497⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row033 : Segment quarter 33 0 512 147396 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment033_000 segment033_032) (Segment.join segment033_064 segment033_096)) (Segment.join (Segment.join segment033_128 segment033_160) (Segment.join segment033_192 segment033_224))) (Segment.join (Segment.join (Segment.join segment033_256 segment033_288) (Segment.join segment033_320 segment033_352)) (Segment.join (Segment.join segment033_384 segment033_416) (Segment.join segment033_448 segment033_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_000 : Segment quarter 34 0 32 21267 :=
  Segment.checked 0 32 21267 [
    ⟨119, [⟨0,96⟩, ⟨96,494⟩]⟩, ⟨126, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨132, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩, ⟨139, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩,
    ⟨157, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩, ⟨163, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩,
    ⟨169, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩, ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩,
    ⟨180, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩, ⟨186, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩,
    ⟨191, [⟨0,192⟩, ⟨192,472⟩]⟩, ⟨197, [⟨0,192⟩, ⟨192,470⟩]⟩,
    ⟨202, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨207, [⟨0,192⟩, ⟨192,465⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨216, [⟨0,192⟩, ⟨192,460⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨225, [⟨0,192⟩, ⟨192,455⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,452⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,449⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨245, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨249, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨252, [⟨0,192⟩, ⟨192,434⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,431⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,428⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨264, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,418⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_032 : Segment quarter 34 32 64 19888 :=
  Segment.checked 32 64 19888 [
    ⟨269, [⟨0,192⟩, ⟨192,414⟩]⟩, ⟨271, [⟨0,192⟩, ⟨192,410⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,407⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,403⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,396⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,392⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,388⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,384⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,380⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,376⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,363⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,350⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨277, [⟨0,288⟩, ⟨288,336⟩]⟩,
    ⟨276, [⟨0,324⟩, ⟨324,331⟩]⟩, ⟨274, [⟨0,325⟩, ⟨325,326⟩]⟩,
    ⟨272, [⟨0,321⟩]⟩, ⟨269, [⟨0,316⟩]⟩,
    ⟨267, [⟨0,311⟩]⟩, ⟨264, [⟨0,306⟩]⟩,
    ⟨261, [⟨0,301⟩]⟩, ⟨258, [⟨0,296⟩]⟩,
    ⟨255, [⟨0,290⟩]⟩, ⟨251, [⟨0,285⟩]⟩,
    ⟨247, [⟨0,279⟩]⟩,
    ⟨243, [⟨0,274⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_064 : Segment quarter 34 64 96 8238 :=
  Segment.checked 64 96 8238 [
    ⟨239, [⟨0,268⟩]⟩, ⟨235, [⟨0,262⟩]⟩,
    ⟨230, [⟨0,256⟩]⟩, ⟨225, [⟨0,250⟩]⟩,
    ⟨220, [⟨0,244⟩]⟩, ⟨214, [⟨0,237⟩]⟩,
    ⟨209, [⟨0,231⟩]⟩, ⟨203, [⟨0,224⟩]⟩,
    ⟨197, [⟨0,217⟩]⟩, ⟨190, [⟨0,210⟩]⟩,
    ⟨184, [⟨0,203⟩]⟩, ⟨177, [⟨0,195⟩]⟩,
    ⟨169, [⟨0,187⟩]⟩, ⟨161, [⟨0,179⟩]⟩,
    ⟨153, [⟨0,170⟩]⟩, ⟨144, [⟨0,160⟩]⟩,
    ⟨135, [⟨0,151⟩]⟩, ⟨125, [⟨0,140⟩]⟩,
    ⟨115, [⟨0,128⟩]⟩, ⟨103, [⟨0,116⟩]⟩,
    ⟨90, [⟨0,102⟩]⟩, ⟨75, [⟨0,85⟩]⟩,
    ⟨57, [⟨0,64⟩]⟩, ⟨30, [⟨0,32⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, [⟨223,270⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_096 : Segment quarter 34 96 128 6675 :=
  Segment.checked 96 128 6675 [
    ⟨0, [⟨211,281⟩]⟩, ⟨0, [⟨201,288⟩]⟩,
    ⟨0, [⟨193,294⟩]⟩, ⟨0, [⟨185,299⟩]⟩,
    ⟨0, [⟨178,304⟩]⟩, ⟨0, [⟨171,308⟩]⟩,
    ⟨0, [⟨165,312⟩]⟩, ⟨0, [⟨159,315⟩]⟩,
    ⟨0, [⟨153,318⟩]⟩, ⟨0, [⟨147,321⟩]⟩,
    ⟨0, [⟨142,323⟩]⟩, ⟨0, [⟨136,326⟩]⟩,
    ⟨0, [⟨131,328⟩]⟩, ⟨0, [⟨126,330⟩]⟩,
    ⟨0, [⟨121,332⟩]⟩, ⟨0, [⟨116,334⟩]⟩,
    ⟨0, [⟨111,335⟩]⟩, ⟨0, [⟨107,337⟩]⟩,
    ⟨0, [⟨102,338⟩]⟩, ⟨0, [⟨98,339⟩]⟩,
    ⟨0, [⟨93,340⟩]⟩, ⟨0, [⟨89,341⟩]⟩,
    ⟨0, [⟨85,342⟩]⟩, ⟨0, [⟨80,342⟩]⟩,
    ⟨0, [⟨76,343⟩]⟩, ⟨0, [⟨72,343⟩]⟩,
    ⟨0, [⟨68,344⟩]⟩, ⟨0, [⟨64,344⟩]⟩,
    ⟨0, [⟨61,344⟩]⟩, ⟨0, [⟨57,344⟩]⟩,
    ⟨0, [⟨53,344⟩]⟩,
    ⟨0, [⟨50,343⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_128 : Segment quarter 34 128 160 10645 :=
  Segment.checked 128 160 10645 [
    ⟨0, [⟨46,343⟩]⟩, ⟨0, [⟨43,342⟩]⟩,
    ⟨0, [⟨40,341⟩]⟩, ⟨0, [⟨37,341⟩]⟩,
    ⟨0, [⟨34,340⟩]⟩, ⟨0, [⟨31,339⟩]⟩,
    ⟨0, [⟨28,338⟩]⟩, ⟨0, [⟨25,337⟩]⟩,
    ⟨0, [⟨23,335⟩]⟩, ⟨0, [⟨20,334⟩]⟩,
    ⟨0, [⟨18,332⟩]⟩, ⟨0, [⟨16,331⟩]⟩,
    ⟨0, [⟨14,329⟩]⟩, ⟨0, [⟨12,327⟩]⟩,
    ⟨0, [⟨11,325⟩]⟩, ⟨0, [⟨10,323⟩]⟩,
    ⟨0, [⟨9,321⟩]⟩, ⟨0, [⟨8,319⟩]⟩,
    ⟨0, [⟨8,317⟩]⟩, ⟨0, [⟨8,314⟩]⟩,
    ⟨0, [⟨8,312⟩]⟩, ⟨38, [⟨8,309⟩]⟩,
    ⟨55, [⟨8,306⟩]⟩, ⟨67, [⟨8,303⟩]⟩,
    ⟨77, [⟨7,300⟩]⟩, ⟨85, [⟨6,297⟩]⟩,
    ⟨93, [⟨3,294⟩]⟩, ⟨100, [⟨0,291⟩]⟩,
    ⟨106, [⟨0,287⟩]⟩, ⟨111, [⟨0,283⟩]⟩,
    ⟨116, [⟨0,280⟩]⟩,
    ⟨120, [⟨0,276⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_160 : Segment quarter 34 160 192 9216 :=
  Segment.checked 160 192 9216 [
    ⟨124, [⟨0,272⟩]⟩, ⟨128, [⟨0,268⟩]⟩,
    ⟨131, [⟨0,264⟩]⟩, ⟨134, [⟨0,259⟩]⟩,
    ⟨136, [⟨0,255⟩]⟩, ⟨139, [⟨0,250⟩]⟩,
    ⟨140, [⟨0,245⟩]⟩, ⟨142, [⟨0,241⟩]⟩,
    ⟨143, [⟨0,235⟩]⟩, ⟨143, [⟨0,230⟩]⟩,
    ⟨144, [⟨0,225⟩]⟩, ⟨143, [⟨0,219⟩]⟩,
    ⟨143, [⟨0,213⟩]⟩, ⟨142, [⟨0,207⟩]⟩,
    ⟨140, [⟨0,201⟩]⟩, ⟨138, [⟨0,195⟩]⟩,
    ⟨136, [⟨0,188⟩]⟩, ⟨133, [⟨0,181⟩]⟩,
    ⟨130, [⟨0,174⟩]⟩, ⟨126, [⟨0,166⟩]⟩,
    ⟨122, [⟨0,158⟩]⟩, ⟨117, [⟨0,150⟩]⟩,
    ⟨112, [⟨0,141⟩]⟩, ⟨106, [⟨0,131⟩]⟩,
    ⟨99, [⟨0,121⟩]⟩, ⟨91, [⟨0,110⟩]⟩,
    ⟨82, [⟨0,97⟩]⟩, ⟨71, [⟨0,83⟩]⟩,
    ⟨57, [⟨0,66⟩]⟩, ⟨38, [⟨0,41⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_192 : Segment quarter 34 192 224 0 :=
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
theorem segment034_224 : Segment quarter 34 224 256 0 :=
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
theorem segment034_256 : Segment quarter 34 256 288 0 :=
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
theorem segment034_288 : Segment quarter 34 288 320 4823 :=
  Segment.checked 288 320 4823 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨20, []⟩, ⟨39, [⟨0,39⟩]⟩,
    ⟨50, [⟨0,57⟩]⟩, ⟨59, [⟨0,70⟩]⟩,
    ⟨65, [⟨0,81⟩]⟩, ⟨71, [⟨0,91⟩]⟩,
    ⟨75, [⟨0,99⟩]⟩, ⟨79, [⟨0,107⟩]⟩,
    ⟨81, [⟨0,115⟩]⟩, ⟨83, [⟨0,121⟩]⟩,
    ⟨84, [⟨0,128⟩]⟩, ⟨85, [⟨0,134⟩]⟩,
    ⟨84, [⟨0,139⟩]⟩, ⟨83, [⟨0,145⟩]⟩,
    ⟨81, [⟨0,150⟩]⟩, ⟨79, [⟨0,155⟩]⟩,
    ⟨76, [⟨6,159⟩]⟩, ⟨72, [⟨8,164⟩]⟩,
    ⟨67, [⟨10,168⟩]⟩, ⟨61, [⟨11,172⟩]⟩,
    ⟨54, [⟨11,176⟩]⟩, ⟨45, [⟨11,179⟩]⟩,
    ⟨32, [⟨11,183⟩]⟩, ⟨0, [⟨11,186⟩]⟩,
    ⟨0, [⟨11,189⟩]⟩,
    ⟨0, [⟨11,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_320 : Segment quarter 34 320 352 4293 :=
  Segment.checked 320 352 4293 [
    ⟨0, [⟨11,195⟩]⟩, ⟨0, [⟨12,197⟩]⟩,
    ⟨0, [⟨13,200⟩]⟩, ⟨0, [⟨14,202⟩]⟩,
    ⟨0, [⟨16,204⟩]⟩, ⟨0, [⟨17,206⟩]⟩,
    ⟨0, [⟨20,208⟩]⟩, ⟨0, [⟨22,209⟩]⟩,
    ⟨0, [⟨25,211⟩]⟩, ⟨0, [⟨28,212⟩]⟩,
    ⟨0, [⟨31,213⟩]⟩, ⟨0, [⟨35,214⟩]⟩,
    ⟨0, [⟨39,214⟩]⟩, ⟨0, [⟨43,215⟩]⟩,
    ⟨0, [⟨47,215⟩]⟩, ⟨0, [⟨51,215⟩]⟩,
    ⟨0, [⟨56,215⟩]⟩, ⟨0, [⟨60,214⟩]⟩,
    ⟨0, [⟨65,214⟩]⟩, ⟨0, [⟨71,212⟩]⟩,
    ⟨0, [⟨76,211⟩]⟩, ⟨0, [⟨82,209⟩]⟩,
    ⟨0, [⟨89,207⟩]⟩, ⟨0, [⟨96,204⟩]⟩,
    ⟨0, [⟨103,200⟩]⟩, ⟨0, [⟨112,196⟩]⟩,
    ⟨0, [⟨122,190⟩]⟩, ⟨0, [⟨134,181⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_352 : Segment quarter 34 352 384 0 :=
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
theorem segment034_384 : Segment quarter 34 384 416 6279 :=
  Segment.checked 384 416 6279 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨51, [⟨0,57⟩]⟩,
    ⟨72, [⟨0,82⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨103, [⟨0,118⟩]⟩, ⟨115, [⟨0,132⟩]⟩,
    ⟨126, [⟨0,144⟩]⟩, ⟨136, [⟨0,156⟩]⟩,
    ⟨145, [⟨0,167⟩]⟩, ⟨154, [⟨0,177⟩]⟩,
    ⟨162, [⟨0,187⟩]⟩, ⟨169, [⟨0,196⟩]⟩,
    ⟨176, [⟨0,205⟩]⟩, ⟨183, [⟨0,213⟩]⟩,
    ⟨190, [⟨0,221⟩]⟩, ⟨196, [⟨0,229⟩]⟩,
    ⟨201, [⟨0,237⟩]⟩, ⟨207, [⟨0,244⟩]⟩,
    ⟨212, [⟨0,251⟩]⟩,
    ⟨216, [⟨0,258⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_416 : Segment quarter 34 416 448 19166 :=
  Segment.checked 416 448 19166 [
    ⟨221, [⟨0,265⟩]⟩, ⟨225, [⟨0,272⟩]⟩,
    ⟨229, [⟨0,278⟩]⟩, ⟨233, [⟨0,284⟩]⟩,
    ⟨236, [⟨0,290⟩]⟩, ⟨240, [⟨0,296⟩]⟩,
    ⟨243, [⟨0,302⟩]⟩, ⟨245, [⟨0,308⟩]⟩,
    ⟨248, [⟨0,314⟩]⟩, ⟨250, [⟨0,319⟩]⟩,
    ⟨252, [⟨0,325⟩]⟩, ⟨254, [⟨0,330⟩]⟩,
    ⟨256, [⟨0,335⟩]⟩, ⟨257, [⟨0,341⟩]⟩,
    ⟨258, [⟨0,346⟩]⟩, ⟨259, [⟨0,351⟩]⟩,
    ⟨260, [⟨0,356⟩]⟩, ⟨260, [⟨0,360⟩]⟩,
    ⟨261, [⟨0,365⟩]⟩, ⟨260, [⟨0,370⟩]⟩,
    ⟨260, [⟨0,374⟩]⟩, ⟨260, [⟨0,379⟩]⟩,
    ⟨259, [⟨0,383⟩]⟩, ⟨258, [⟨0,387⟩]⟩,
    ⟨257, [⟨0,392⟩]⟩, ⟨255, [⟨0,396⟩]⟩,
    ⟨254, [⟨0,400⟩]⟩, ⟨252, [⟨0,404⟩]⟩,
    ⟨250, [⟨0,408⟩]⟩, ⟨248, [⟨0,412⟩]⟩,
    ⟨246, [⟨0,416⟩]⟩,
    ⟨243, [⟨0,419⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_448 : Segment quarter 34 448 480 20460 :=
  Segment.checked 448 480 20460 [
    ⟨241, [⟨0,423⟩]⟩, ⟨238, [⟨0,426⟩]⟩,
    ⟨235, [⟨0,430⟩]⟩, ⟨232, [⟨0,433⟩]⟩,
    ⟨228, [⟨0,437⟩]⟩, ⟨225, [⟨0,440⟩]⟩,
    ⟨221, [⟨0,443⟩]⟩, ⟨217, [⟨0,446⟩]⟩,
    ⟨213, [⟨0,449⟩]⟩, ⟨209, [⟨0,452⟩]⟩,
    ⟨205, [⟨0,455⟩]⟩, ⟨201, [⟨0,458⟩]⟩,
    ⟨196, [⟨0,461⟩]⟩, ⟨191, [⟨0,463⟩]⟩,
    ⟨186, [⟨0,466⟩]⟩, ⟨181, [⟨0,468⟩]⟩,
    ⟨176, [⟨0,471⟩]⟩, ⟨171, [⟨0,473⟩]⟩,
    ⟨166, [⟨0,475⟩]⟩, ⟨160, [⟨0,477⟩]⟩,
    ⟨154, [⟨0,480⟩]⟩, ⟨149, [⟨0,482⟩]⟩,
    ⟨143, [⟨0,484⟩]⟩, ⟨137, [⟨0,485⟩]⟩,
    ⟨131, [⟨0,487⟩]⟩, ⟨124, [⟨0,489⟩]⟩,
    ⟨118, [⟨0,491⟩]⟩, ⟨112, [⟨0,492⟩]⟩,
    ⟨105, [⟨0,494⟩]⟩, ⟨98, [⟨0,495⟩]⟩,
    ⟨92, [⟨0,497⟩]⟩,
    ⟨85, [⟨0,498⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment034_480 : Segment quarter 34 480 512 16440 :=
  Segment.checked 480 512 16440 [
    ⟨78, [⟨0,499⟩]⟩, ⟨70, [⟨14,500⟩]⟩,
    ⟨63, [⟨18,501⟩]⟩, ⟨55, [⟨20,502⟩]⟩,
    ⟨47, [⟨22,503⟩]⟩, ⟨38, [⟨23,504⟩]⟩,
    ⟨29, [⟨24,505⟩]⟩, ⟨16, [⟨24,505⟩]⟩,
    ⟨0, [⟨25,506⟩]⟩, ⟨0, [⟨26,506⟩]⟩,
    ⟨0, [⟨28,507⟩]⟩, ⟨0, [⟨29,507⟩]⟩,
    ⟨0, [⟨31,507⟩]⟩, ⟨0, [⟨34,507⟩]⟩,
    ⟨0, [⟨37,507⟩]⟩, ⟨0, [⟨40,507⟩]⟩,
    ⟨0, [⟨44,507⟩]⟩, ⟨0, [⟨48,507⟩]⟩,
    ⟨0, [⟨52,507⟩]⟩, ⟨15, [⟨56,506⟩]⟩,
    ⟨28, [⟨60,506⟩]⟩, ⟨38, [⟨64,505⟩]⟩,
    ⟨46, [⟨0,2⟩, ⟨68,505⟩]⟩, ⟨54, [⟨0,22⟩, ⟨71,504⟩]⟩,
    ⟨62, [⟨0,32⟩, ⟨74,503⟩]⟩, ⟨70, [⟨0,41⟩, ⟨76,502⟩]⟩,
    ⟨77, [⟨0,49⟩, ⟨76,501⟩]⟩, ⟨85, [⟨0,58⟩, ⟨76,500⟩]⟩,
    ⟨92, [⟨0,48⟩, ⟨48,72⟩, ⟨72,96⟩, ⟨96,499⟩]⟩, ⟨99, [⟨0,72⟩, ⟨72,96⟩, ⟨96,498⟩]⟩,
    ⟨106, [⟨0,48⟩, ⟨48,96⟩, ⟨96,497⟩]⟩,
    ⟨112, [⟨0,48⟩, ⟨48,96⟩, ⟨96,496⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row034 : Segment quarter 34 0 512 147390 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment034_000 segment034_032) (Segment.join segment034_064 segment034_096)) (Segment.join (Segment.join segment034_128 segment034_160) (Segment.join segment034_192 segment034_224))) (Segment.join (Segment.join (Segment.join segment034_256 segment034_288) (Segment.join segment034_320 segment034_352)) (Segment.join (Segment.join segment034_384 segment034_416) (Segment.join segment034_448 segment034_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_000 : Segment quarter 35 0 32 21299 :=
  Segment.checked 0 32 21299 [
    ⟨122, [⟨0,96⟩, ⟨96,493⟩]⟩, ⟨129, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩,
    ⟨135, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩, ⟨142, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩, ⟨166, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩,
    ⟨172, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩, ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩,
    ⟨183, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩, ⟨189, [⟨0,192⟩, ⟨192,473⟩]⟩,
    ⟨194, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨199, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨204, [⟨0,192⟩, ⟨192,466⟩]⟩, ⟨209, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,461⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨223, [⟨0,192⟩, ⟨192,456⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,453⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨236, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,445⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,442⟩]⟩,
    ⟨247, [⟨0,192⟩, ⟨192,439⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,436⟩]⟩,
    ⟨254, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨257, [⟨0,192⟩, ⟨192,429⟩]⟩,
    ⟨260, [⟨0,192⟩, ⟨192,426⟩]⟩, ⟨263, [⟨0,192⟩, ⟨192,423⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨268, [⟨0,192⟩, ⟨192,416⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_032 : Segment quarter 35 32 64 19812 :=
  Segment.checked 32 64 19812 [
    ⟨270, [⟨0,192⟩, ⟨192,412⟩]⟩, ⟨273, [⟨0,192⟩, ⟨192,409⟩]⟩,
    ⟨274, [⟨0,192⟩, ⟨192,405⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,401⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,390⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,386⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,382⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,378⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,373⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,365⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,361⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,356⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,352⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨280, [⟨0,288⟩, ⟨288,343⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨277, [⟨0,324⟩, ⟨324,333⟩]⟩,
    ⟨275, [⟨0,324⟩, ⟨324,329⟩]⟩, ⟨273, [⟨0,324⟩]⟩,
    ⟨271, [⟨0,319⟩]⟩, ⟨268, [⟨0,314⟩]⟩,
    ⟨266, [⟨0,309⟩]⟩, ⟨263, [⟨0,304⟩]⟩,
    ⟨260, [⟨0,298⟩]⟩, ⟨257, [⟨0,293⟩]⟩,
    ⟨253, [⟨0,288⟩]⟩, ⟨249, [⟨0,282⟩]⟩,
    ⟨246, [⟨0,277⟩]⟩,
    ⟨242, [⟨0,271⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_064 : Segment quarter 35 64 96 8065 :=
  Segment.checked 64 96 8065 [
    ⟨237, [⟨0,265⟩]⟩, ⟨233, [⟨0,259⟩]⟩,
    ⟨228, [⟨0,253⟩]⟩, ⟨223, [⟨0,247⟩]⟩,
    ⟨218, [⟨0,241⟩]⟩, ⟨212, [⟨0,234⟩]⟩,
    ⟨206, [⟨0,228⟩]⟩, ⟨200, [⟨0,221⟩]⟩,
    ⟨194, [⟨0,214⟩]⟩, ⟨188, [⟨0,207⟩]⟩,
    ⟨181, [⟨0,199⟩]⟩, ⟨173, [⟨0,191⟩]⟩,
    ⟨166, [⟨0,183⟩]⟩, ⟨158, [⟨0,175⟩]⟩,
    ⟨150, [⟨0,166⟩]⟩, ⟨141, [⟨0,156⟩]⟩,
    ⟨131, [⟨0,146⟩]⟩, ⟨121, [⟨0,135⟩]⟩,
    ⟨110, [⟨0,123⟩]⟩, ⟨98, [⟨0,110⟩]⟩,
    ⟨85, [⟨0,95⟩]⟩, ⟨69, [⟨0,77⟩]⟩,
    ⟨48, [⟨0,54⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨225,271⟩]⟩,
    ⟨0, [⟨212,282⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_096 : Segment quarter 35 96 128 6899 :=
  Segment.checked 96 128 6899 [
    ⟨0, [⟨202,289⟩]⟩, ⟨0, [⟨194,295⟩]⟩,
    ⟨0, [⟨186,300⟩]⟩, ⟨0, [⟨179,305⟩]⟩,
    ⟨0, [⟨173,309⟩]⟩, ⟨0, [⟨166,313⟩]⟩,
    ⟨0, [⟨160,316⟩]⟩, ⟨0, [⟨154,319⟩]⟩,
    ⟨0, [⟨149,322⟩]⟩, ⟨0, [⟨143,325⟩]⟩,
    ⟨0, [⟨138,327⟩]⟩, ⟨0, [⟨133,329⟩]⟩,
    ⟨0, [⟨127,331⟩]⟩, ⟨0, [⟨122,333⟩]⟩,
    ⟨0, [⟨117,335⟩]⟩, ⟨0, [⟨113,336⟩]⟩,
    ⟨0, [⟨108,338⟩]⟩, ⟨0, [⟨103,339⟩]⟩,
    ⟨0, [⟨99,340⟩]⟩, ⟨0, [⟨94,341⟩]⟩,
    ⟨0, [⟨90,342⟩]⟩, ⟨0, [⟨86,343⟩]⟩,
    ⟨0, [⟨82,344⟩]⟩, ⟨0, [⟨77,344⟩]⟩,
    ⟨0, [⟨73,345⟩]⟩, ⟨0, [⟨69,345⟩]⟩,
    ⟨0, [⟨66,345⟩]⟩, ⟨0, [⟨62,345⟩]⟩,
    ⟨0, [⟨58,345⟩]⟩, ⟨0, [⟨54,345⟩]⟩,
    ⟨0, [⟨51,345⟩]⟩,
    ⟨0, [⟨47,344⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_128 : Segment quarter 35 128 160 10781 :=
  Segment.checked 128 160 10781 [
    ⟨0, [⟨44,344⟩]⟩, ⟨0, [⟨41,343⟩]⟩,
    ⟨0, [⟨38,343⟩]⟩, ⟨0, [⟨35,342⟩]⟩,
    ⟨0, [⟨32,341⟩]⟩, ⟨0, [⟨29,340⟩]⟩,
    ⟨0, [⟨26,339⟩]⟩, ⟨0, [⟨24,337⟩]⟩,
    ⟨0, [⟨21,336⟩]⟩, ⟨0, [⟨19,335⟩]⟩,
    ⟨0, [⟨17,333⟩]⟩, ⟨0, [⟨15,331⟩]⟩,
    ⟨0, [⟨13,330⟩]⟩, ⟨0, [⟨11,328⟩]⟩,
    ⟨0, [⟨10,326⟩]⟩, ⟨0, [⟨9,324⟩]⟩,
    ⟨0, [⟨9,322⟩]⟩, ⟨0, [⟨8,319⟩]⟩,
    ⟨0, [⟨8,317⟩]⟩, ⟨0, [⟨8,314⟩]⟩,
    ⟨31, [⟨8,312⟩]⟩, ⟨50, [⟨8,309⟩]⟩,
    ⟨63, [⟨8,306⟩]⟩, ⟨74, [⟨7,303⟩]⟩,
    ⟨83, [⟨6,300⟩]⟩, ⟨91, [⟨4,297⟩]⟩,
    ⟨98, [⟨0,293⟩]⟩, ⟨104, [⟨0,290⟩]⟩,
    ⟨110, [⟨0,286⟩]⟩, ⟨115, [⟨0,283⟩]⟩,
    ⟨119, [⟨0,279⟩]⟩,
    ⟨124, [⟨0,275⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_160 : Segment quarter 35 160 192 9106 :=
  Segment.checked 160 192 9106 [
    ⟨127, [⟨0,271⟩]⟩, ⟨131, [⟨0,267⟩]⟩,
    ⟨134, [⟨0,263⟩]⟩, ⟨136, [⟨0,258⟩]⟩,
    ⟨138, [⟨0,254⟩]⟩, ⟨140, [⟨0,249⟩]⟩,
    ⟨142, [⟨0,244⟩]⟩, ⟨143, [⟨0,239⟩]⟩,
    ⟨144, [⟨0,234⟩]⟩, ⟨144, [⟨0,229⟩]⟩,
    ⟨144, [⟨0,223⟩]⟩, ⟨144, [⟨0,217⟩]⟩,
    ⟨143, [⟨0,212⟩]⟩, ⟨142, [⟨0,206⟩]⟩,
    ⟨140, [⟨0,199⟩]⟩, ⟨138, [⟨0,193⟩]⟩,
    ⟨135, [⟨0,186⟩]⟩, ⟨132, [⟨0,179⟩]⟩,
    ⟨129, [⟨0,171⟩]⟩, ⟨125, [⟨0,164⟩]⟩,
    ⟨121, [⟨0,155⟩]⟩, ⟨115, [⟨0,147⟩]⟩,
    ⟨110, [⟨0,138⟩]⟩, ⟨103, [⟨0,128⟩]⟩,
    ⟨96, [⟨0,117⟩]⟩, ⟨88, [⟨0,105⟩]⟩,
    ⟨78, [⟨0,92⟩]⟩, ⟨66, [⟨0,77⟩]⟩,
    ⟨50, [⟨0,57⟩]⟩, ⟨27, [⟨0,27⟩]⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_192 : Segment quarter 35 192 224 0 :=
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
theorem segment035_224 : Segment quarter 35 224 256 0 :=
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
theorem segment035_256 : Segment quarter 35 256 288 0 :=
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
theorem segment035_288 : Segment quarter 35 288 320 4850 :=
  Segment.checked 288 320 4850 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨29, [⟨0,21⟩]⟩, ⟨44, [⟨0,46⟩]⟩,
    ⟨54, [⟨0,62⟩]⟩, ⟨61, [⟨0,74⟩]⟩,
    ⟨67, [⟨0,85⟩]⟩, ⟨72, [⟨0,94⟩]⟩,
    ⟨76, [⟨0,102⟩]⟩, ⟨79, [⟨0,110⟩]⟩,
    ⟨82, [⟨0,117⟩]⟩, ⟨83, [⟨0,123⟩]⟩,
    ⟨84, [⟨0,129⟩]⟩, ⟨84, [⟨0,135⟩]⟩,
    ⟨83, [⟨0,141⟩]⟩, ⟨81, [⟨0,146⟩]⟩,
    ⟨79, [⟨0,151⟩]⟩, ⟨76, [⟨4,156⟩]⟩,
    ⟨73, [⟨8,160⟩]⟩, ⟨68, [⟨10,165⟩]⟩,
    ⟨63, [⟨11,169⟩]⟩, ⟨56, [⟨11,172⟩]⟩,
    ⟨48, [⟨11,176⟩]⟩, ⟨36, [⟨11,180⟩]⟩,
    ⟨18, [⟨11,183⟩]⟩, ⟨0, [⟨11,186⟩]⟩,
    ⟨0, [⟨11,189⟩]⟩,
    ⟨0, [⟨11,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_320 : Segment quarter 35 320 352 4078 :=
  Segment.checked 320 352 4078 [
    ⟨0, [⟨12,195⟩]⟩, ⟨0, [⟨12,197⟩]⟩,
    ⟨0, [⟨13,199⟩]⟩, ⟨0, [⟨15,201⟩]⟩,
    ⟨0, [⟨17,203⟩]⟩, ⟨0, [⟨19,205⟩]⟩,
    ⟨0, [⟨22,207⟩]⟩, ⟨0, [⟨24,208⟩]⟩,
    ⟨0, [⟨27,209⟩]⟩, ⟨0, [⟨31,210⟩]⟩,
    ⟨0, [⟨34,211⟩]⟩, ⟨0, [⟨38,212⟩]⟩,
    ⟨0, [⟨41,213⟩]⟩, ⟨0, [⟨46,213⟩]⟩,
    ⟨0, [⟨50,213⟩]⟩, ⟨0, [⟨54,213⟩]⟩,
    ⟨0, [⟨59,212⟩]⟩, ⟨0, [⟨64,212⟩]⟩,
    ⟨0, [⟨69,210⟩]⟩, ⟨0, [⟨75,209⟩]⟩,
    ⟨0, [⟨81,207⟩]⟩, ⟨0, [⟨87,205⟩]⟩,
    ⟨0, [⟨94,202⟩]⟩, ⟨0, [⟨102,199⟩]⟩,
    ⟨0, [⟨110,194⟩]⟩, ⟨0, [⟨120,188⟩]⟩,
    ⟨0, [⟨133,180⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_352 : Segment quarter 35 352 384 0 :=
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
theorem segment035_384 : Segment quarter 35 384 416 6505 :=
  Segment.checked 384 416 6505 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨32, [⟨0,35⟩]⟩, ⟨60, [⟨0,69⟩]⟩,
    ⟨79, [⟨0,91⟩]⟩, ⟨95, [⟨0,108⟩]⟩,
    ⟨108, [⟨0,123⟩]⟩, ⟨119, [⟨0,137⟩]⟩,
    ⟨130, [⟨0,149⟩]⟩, ⟨140, [⟨0,161⟩]⟩,
    ⟨149, [⟨0,171⟩]⟩, ⟨157, [⟨0,181⟩]⟩,
    ⟨165, [⟨0,191⟩]⟩, ⟨172, [⟨0,200⟩]⟩,
    ⟨179, [⟨0,208⟩]⟩, ⟨186, [⟨0,217⟩]⟩,
    ⟨192, [⟨0,225⟩]⟩, ⟨198, [⟨0,232⟩]⟩,
    ⟨203, [⟨0,240⟩]⟩, ⟨209, [⟨0,247⟩]⟩,
    ⟨214, [⟨0,254⟩]⟩,
    ⟨218, [⟨0,261⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_416 : Segment quarter 35 416 448 19236 :=
  Segment.checked 416 448 19236 [
    ⟨223, [⟨0,268⟩]⟩, ⟨227, [⟨0,274⟩]⟩,
    ⟨231, [⟨0,281⟩]⟩, ⟨234, [⟨0,287⟩]⟩,
    ⟨238, [⟨0,293⟩]⟩, ⟨241, [⟨0,299⟩]⟩,
    ⟨244, [⟨0,305⟩]⟩, ⟨246, [⟨0,311⟩]⟩,
    ⟨249, [⟨0,316⟩]⟩, ⟨251, [⟨0,322⟩]⟩,
    ⟨253, [⟨0,327⟩]⟩, ⟨254, [⟨0,332⟩]⟩,
    ⟨256, [⟨0,338⟩]⟩, ⟨257, [⟨0,343⟩]⟩,
    ⟨258, [⟨0,348⟩]⟩, ⟨259, [⟨0,353⟩]⟩,
    ⟨260, [⟨0,358⟩]⟩, ⟨260, [⟨0,362⟩]⟩,
    ⟨260, [⟨0,367⟩]⟩, ⟨260, [⟨0,372⟩]⟩,
    ⟨259, [⟨0,376⟩]⟩, ⟨259, [⟨0,381⟩]⟩,
    ⟨258, [⟨0,385⟩]⟩, ⟨257, [⟨0,389⟩]⟩,
    ⟨256, [⟨0,394⟩]⟩, ⟨254, [⟨0,398⟩]⟩,
    ⟨252, [⟨0,402⟩]⟩, ⟨251, [⟨0,406⟩]⟩,
    ⟨249, [⟨0,410⟩]⟩, ⟨246, [⟨0,413⟩]⟩,
    ⟨244, [⟨0,417⟩]⟩,
    ⟨242, [⟨0,421⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_448 : Segment quarter 35 448 480 20389 :=
  Segment.checked 448 480 20389 [
    ⟨239, [⟨0,424⟩]⟩, ⟨236, [⟨0,428⟩]⟩,
    ⟨233, [⟨0,431⟩]⟩, ⟨230, [⟨0,435⟩]⟩,
    ⟨226, [⟨0,438⟩]⟩, ⟨223, [⟨0,441⟩]⟩,
    ⟨219, [⟨0,444⟩]⟩, ⟨215, [⟨0,447⟩]⟩,
    ⟨211, [⟨0,450⟩]⟩, ⟨207, [⟨0,453⟩]⟩,
    ⟨202, [⟨0,456⟩]⟩, ⟨198, [⟨0,459⟩]⟩,
    ⟨193, [⟨0,462⟩]⟩, ⟨188, [⟨0,464⟩]⟩,
    ⟨183, [⟨0,467⟩]⟩, ⟨178, [⟨0,469⟩]⟩,
    ⟨173, [⟨0,472⟩]⟩, ⟨168, [⟨0,474⟩]⟩,
    ⟨162, [⟨0,476⟩]⟩, ⟨157, [⟨0,478⟩]⟩,
    ⟨151, [⟨0,480⟩]⟩, ⟨145, [⟨0,482⟩]⟩,
    ⟨139, [⟨0,484⟩]⟩, ⟨133, [⟨0,486⟩]⟩,
    ⟨127, [⟨0,488⟩]⟩, ⟨121, [⟨0,490⟩]⟩,
    ⟨114, [⟨0,491⟩]⟩, ⟨108, [⟨0,493⟩]⟩,
    ⟨101, [⟨0,494⟩]⟩, ⟨94, [⟨0,496⟩]⟩,
    ⟨88, [⟨0,497⟩]⟩,
    ⟨80, [⟨0,498⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment035_480 : Segment quarter 35 480 512 16427 :=
  Segment.checked 480 512 16427 [
    ⟨73, [⟨11,499⟩]⟩, ⟨66, [⟨16,500⟩]⟩,
    ⟨58, [⟨19,501⟩]⟩, ⟨50, [⟨21,502⟩]⟩,
    ⟨42, [⟨22,503⟩]⟩, ⟨32, [⟨23,504⟩]⟩,
    ⟨21, [⟨24,505⟩]⟩, ⟨0, [⟨24,505⟩]⟩,
    ⟨0, [⟨25,506⟩]⟩, ⟨0, [⟨26,506⟩]⟩,
    ⟨0, [⟨28,507⟩]⟩, ⟨0, [⟨30,507⟩]⟩,
    ⟨0, [⟨32,507⟩]⟩, ⟨0, [⟨35,507⟩]⟩,
    ⟨0, [⟨38,507⟩]⟩, ⟨0, [⟨42,507⟩]⟩,
    ⟨0, [⟨46,507⟩]⟩, ⟨0, [⟨50,507⟩]⟩,
    ⟨0, [⟨54,506⟩]⟩, ⟨21, [⟨58,506⟩]⟩,
    ⟨32, [⟨62,505⟩]⟩, ⟨42, [⟨66,505⟩]⟩,
    ⟨50, [⟨0,16⟩, ⟨70,504⟩]⟩, ⟨58, [⟨0,28⟩, ⟨73,503⟩]⟩,
    ⟨66, [⟨0,37⟩, ⟨75,503⟩]⟩, ⟨74, [⟨0,45⟩, ⟨77,502⟩]⟩,
    ⟨81, [⟨0,53⟩, ⟨77,501⟩]⟩, ⟨88, [⟨0,63⟩, ⟨76,192⟩, ⟨192,500⟩]⟩,
    ⟨95, [⟨0,72⟩, ⟨72,96⟩, ⟨96,499⟩]⟩, ⟨102, [⟨0,72⟩, ⟨72,96⟩, ⟨96,497⟩]⟩,
    ⟨109, [⟨0,48⟩, ⟨48,96⟩, ⟨96,496⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨96,495⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row035 : Segment quarter 35 0 512 147447 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment035_000 segment035_032) (Segment.join segment035_064 segment035_096)) (Segment.join (Segment.join segment035_128 segment035_160) (Segment.join segment035_192 segment035_224))) (Segment.join (Segment.join (Segment.join segment035_256 segment035_288) (Segment.join segment035_320 segment035_352)) (Segment.join (Segment.join segment035_384 segment035_416) (Segment.join segment035_448 segment035_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_000 : Segment quarter 36 0 32 21330 :=
  Segment.checked 0 32 21330 [
    ⟨126, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩, ⟨132, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩,
    ⟨139, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩, ⟨145, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩,
    ⟨151, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩, ⟨157, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩,
    ⟨163, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩, ⟨169, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩,
    ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩, ⟨181, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩,
    ⟨186, [⟨0,96⟩, ⟨96,192⟩, ⟨192,474⟩]⟩, ⟨191, [⟨0,192⟩, ⟨192,472⟩]⟩,
    ⟨197, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨202, [⟨0,192⟩, ⟨192,467⟩]⟩,
    ⟨207, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨212, [⟨0,192⟩, ⟨192,462⟩]⟩,
    ⟨217, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨221, [⟨0,192⟩, ⟨192,457⟩]⟩,
    ⟨226, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨230, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨234, [⟨0,192⟩, ⟨192,449⟩]⟩, ⟨238, [⟨0,192⟩, ⟨192,446⟩]⟩,
    ⟨242, [⟨0,192⟩, ⟨192,443⟩]⟩, ⟨246, [⟨0,192⟩, ⟨192,440⟩]⟩,
    ⟨249, [⟨0,192⟩, ⟨192,437⟩]⟩, ⟨253, [⟨0,192⟩, ⟨192,434⟩]⟩,
    ⟨256, [⟨0,192⟩, ⟨192,431⟩]⟩, ⟨259, [⟨0,192⟩, ⟨192,427⟩]⟩,
    ⟨262, [⟨0,192⟩, ⟨192,424⟩]⟩, ⟨265, [⟨0,192⟩, ⟨192,421⟩]⟩,
    ⟨267, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,414⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_032 : Segment quarter 36 32 64 19726 :=
  Segment.checked 32 64 19726 [
    ⟨272, [⟨0,192⟩, ⟨192,410⟩]⟩, ⟨274, [⟨0,192⟩, ⟨192,407⟩]⟩,
    ⟨276, [⟨0,192⟩, ⟨192,403⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,399⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,395⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,391⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,387⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,383⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,379⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,375⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,371⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,367⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,363⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,358⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,354⟩]⟩, ⟨282, [⟨0,288⟩, ⟨288,349⟩]⟩,
    ⟨281, [⟨0,288⟩, ⟨288,345⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,340⟩]⟩,
    ⟨278, [⟨0,288⟩, ⟨288,336⟩]⟩, ⟨276, [⟨0,324⟩, ⟨324,331⟩]⟩,
    ⟨274, [⟨0,312⟩, ⟨312,326⟩]⟩, ⟨272, [⟨0,321⟩]⟩,
    ⟨270, [⟨0,316⟩]⟩, ⟨267, [⟨0,311⟩]⟩,
    ⟨265, [⟨0,306⟩]⟩, ⟨262, [⟨0,301⟩]⟩,
    ⟨259, [⟨0,296⟩]⟩, ⟨255, [⟨0,290⟩]⟩,
    ⟨252, [⟨0,285⟩]⟩, ⟨248, [⟨0,280⟩]⟩,
    ⟨244, [⟨0,274⟩]⟩,
    ⟨240, [⟨0,268⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_064 : Segment quarter 36 64 96 7963 :=
  Segment.checked 64 96 7963 [
    ⟨235, [⟨0,262⟩]⟩, ⟨231, [⟨0,257⟩]⟩,
    ⟨226, [⟨0,250⟩]⟩, ⟨221, [⟨0,244⟩]⟩,
    ⟨215, [⟨0,238⟩]⟩, ⟨210, [⟨0,231⟩]⟩,
    ⟨204, [⟨0,225⟩]⟩, ⟨198, [⟨0,218⟩]⟩,
    ⟨191, [⟨0,211⟩]⟩, ⟨185, [⟨0,203⟩]⟩,
    ⟨178, [⟨0,196⟩]⟩, ⟨170, [⟨0,188⟩]⟩,
    ⟨163, [⟨0,180⟩]⟩, ⟨155, [⟨0,171⟩]⟩,
    ⟨146, [⟨0,162⟩]⟩, ⟨137, [⟨0,152⟩]⟩,
    ⟨127, [⟨0,142⟩]⟩, ⟨117, [⟨0,130⟩]⟩,
    ⟨105, [⟨0,118⟩]⟩, ⟨93, [⟨0,104⟩]⟩,
    ⟨78, [⟨0,88⟩]⟩, ⟨61, [⟨0,69⟩]⟩,
    ⟨37, [⟨0,40⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨226,272⟩]⟩,
    ⟨0, [⟨213,282⟩]⟩,
    ⟨0, [⟨204,290⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_096 : Segment quarter 36 96 128 7111 :=
  Segment.checked 96 128 7111 [
    ⟨0, [⟨195,296⟩]⟩, ⟨0, [⟨188,301⟩]⟩,
    ⟨0, [⟨181,306⟩]⟩, ⟨0, [⟨174,310⟩]⟩,
    ⟨0, [⟨168,314⟩]⟩, ⟨0, [⟨161,317⟩]⟩,
    ⟨0, [⟨156,320⟩]⟩, ⟨0, [⟨150,323⟩]⟩,
    ⟨0, [⟨144,326⟩]⟩, ⟨0, [⟨139,328⟩]⟩,
    ⟨0, [⟨134,330⟩]⟩, ⟨0, [⟨129,332⟩]⟩,
    ⟨0, [⟨124,334⟩]⟩, ⟨0, [⟨119,336⟩]⟩,
    ⟨0, [⟨114,338⟩]⟩, ⟨0, [⟨109,339⟩]⟩,
    ⟨0, [⟨105,340⟩]⟩, ⟨0, [⟨100,342⟩]⟩,
    ⟨0, [⟨96,343⟩]⟩, ⟨0, [⟨91,344⟩]⟩,
    ⟨0, [⟨87,344⟩]⟩, ⟨0, [⟨83,345⟩]⟩,
    ⟨0, [⟨79,346⟩]⟩, ⟨0, [⟨75,346⟩]⟩,
    ⟨0, [⟨71,347⟩]⟩, ⟨0, [⟨67,347⟩]⟩,
    ⟨0, [⟨63,347⟩]⟩, ⟨0, [⟨59,347⟩]⟩,
    ⟨0, [⟨56,347⟩]⟩, ⟨0, [⟨52,347⟩]⟩,
    ⟨0, [⟨49,346⟩]⟩,
    ⟨0, [⟨45,346⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_128 : Segment quarter 36 128 160 10903 :=
  Segment.checked 128 160 10903 [
    ⟨0, [⟨42,345⟩]⟩, ⟨0, [⟨39,344⟩]⟩,
    ⟨0, [⟨36,344⟩]⟩, ⟨0, [⟨33,343⟩]⟩,
    ⟨0, [⟨30,342⟩]⟩, ⟨0, [⟨27,341⟩]⟩,
    ⟨0, [⟨24,339⟩]⟩, ⟨0, [⟨22,338⟩]⟩,
    ⟨0, [⟨20,337⟩]⟩, ⟨0, [⟨17,335⟩]⟩,
    ⟨0, [⟨15,333⟩]⟩, ⟨0, [⟨13,332⟩]⟩,
    ⟨0, [⟨12,330⟩]⟩, ⟨0, [⟨11,328⟩]⟩,
    ⟨0, [⟨9,326⟩]⟩, ⟨0, [⟨9,324⟩]⟩,
    ⟨0, [⟨8,322⟩]⟩, ⟨0, [⟨8,319⟩]⟩,
    ⟨0, [⟨8,317⟩]⟩, ⟨21, [⟨8,314⟩]⟩,
    ⟨45, [⟨8,311⟩]⟩, ⟨59, [⟨8,309⟩]⟩,
    ⟨70, [⟨7,306⟩]⟩, ⟨80, [⟨7,303⟩]⟩,
    ⟨88, [⟨5,300⟩]⟩, ⟨96, [⟨0,296⟩]⟩,
    ⟨102, [⟨0,293⟩]⟩, ⟨108, [⟨0,289⟩]⟩,
    ⟨113, [⟨0,286⟩]⟩, ⟨118, [⟨0,282⟩]⟩,
    ⟨123, [⟨0,278⟩]⟩,
    ⟨126, [⟨0,274⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_160 : Segment quarter 36 160 192 8954 :=
  Segment.checked 160 192 8954 [
    ⟨130, [⟨0,270⟩]⟩, ⟨133, [⟨0,266⟩]⟩,
    ⟨136, [⟨0,262⟩]⟩, ⟨138, [⟨0,257⟩]⟩,
    ⟨140, [⟨0,252⟩]⟩, ⟨142, [⟨0,248⟩]⟩,
    ⟨143, [⟨0,243⟩]⟩, ⟨144, [⟨0,238⟩]⟩,
    ⟨145, [⟨0,232⟩]⟩, ⟨145, [⟨0,227⟩]⟩,
    ⟨145, [⟨0,221⟩]⟩, ⟨144, [⟨0,216⟩]⟩,
    ⟨143, [⟨0,210⟩]⟩, ⟨142, [⟨0,204⟩]⟩,
    ⟨140, [⟨0,197⟩]⟩, ⟨138, [⟨0,190⟩]⟩,
    ⟨135, [⟨0,183⟩]⟩, ⟨132, [⟨0,176⟩]⟩,
    ⟨128, [⟨0,169⟩]⟩, ⟨124, [⟨0,161⟩]⟩,
    ⟨119, [⟨0,152⟩]⟩, ⟨114, [⟨0,143⟩]⟩,
    ⟨108, [⟨0,134⟩]⟩, ⟨101, [⟨0,124⟩]⟩,
    ⟨93, [⟨0,113⟩]⟩, ⟨84, [⟨0,100⟩]⟩,
    ⟨73, [⟨0,86⟩]⟩, ⟨60, [⟨0,70⟩]⟩,
    ⟨43, [⟨0,48⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_192 : Segment quarter 36 192 224 0 :=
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
theorem segment036_224 : Segment quarter 36 224 256 0 :=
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
theorem segment036_256 : Segment quarter 36 256 288 0 :=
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
theorem segment036_288 : Segment quarter 36 288 320 4866 :=
  Segment.checked 288 320 4866 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨14, []⟩,
    ⟨36, [⟨0,33⟩]⟩, ⟨48, [⟨0,53⟩]⟩,
    ⟨56, [⟨0,67⟩]⟩, ⟨63, [⟨0,78⟩]⟩,
    ⟨69, [⟨0,88⟩]⟩, ⟨73, [⟨0,97⟩]⟩,
    ⟨77, [⟨0,105⟩]⟩, ⟨80, [⟨0,112⟩]⟩,
    ⟨82, [⟨0,119⟩]⟩, ⟨83, [⟨0,125⟩]⟩,
    ⟨83, [⟨0,131⟩]⟩, ⟨82, [⟨0,137⟩]⟩,
    ⟨81, [⟨0,142⟩]⟩, ⟨79, [⟨0,147⟩]⟩,
    ⟨77, [⟨0,152⟩]⟩, ⟨73, [⟨7,157⟩]⟩,
    ⟨69, [⟨9,161⟩]⟩, ⟨64, [⟨10,165⟩]⟩,
    ⟨58, [⟨11,169⟩]⟩, ⟨50, [⟨11,173⟩]⟩,
    ⟨40, [⟨11,177⟩]⟩, ⟨25, [⟨11,180⟩]⟩,
    ⟨0, [⟨11,183⟩]⟩, ⟨0, [⟨11,186⟩]⟩,
    ⟨0, [⟨11,189⟩]⟩,
    ⟨0, [⟨11,192⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_320 : Segment quarter 36 320 352 3865 :=
  Segment.checked 320 352 3865 [
    ⟨0, [⟨12,194⟩]⟩, ⟨0, [⟨13,197⟩]⟩,
    ⟨0, [⟨15,199⟩]⟩, ⟨0, [⟨16,201⟩]⟩,
    ⟨0, [⟨18,202⟩]⟩, ⟨0, [⟨21,204⟩]⟩,
    ⟨0, [⟨24,206⟩]⟩, ⟨0, [⟨26,207⟩]⟩,
    ⟨0, [⟨30,208⟩]⟩, ⟨0, [⟨33,209⟩]⟩,
    ⟨0, [⟨37,210⟩]⟩, ⟨0, [⟨40,210⟩]⟩,
    ⟨0, [⟨44,211⟩]⟩, ⟨0, [⟨49,211⟩]⟩,
    ⟨0, [⟨53,211⟩]⟩, ⟨0, [⟨58,210⟩]⟩,
    ⟨0, [⟨63,210⟩]⟩, ⟨0, [⟨68,208⟩]⟩,
    ⟨0, [⟨74,207⟩]⟩, ⟨0, [⟨80,205⟩]⟩,
    ⟨0, [⟨86,203⟩]⟩, ⟨0, [⟨93,200⟩]⟩,
    ⟨0, [⟨101,197⟩]⟩, ⟨0, [⟨109,193⟩]⟩,
    ⟨0, [⟨119,187⟩]⟩, ⟨0, [⟨131,178⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_352 : Segment quarter 36 352 384 0 :=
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
theorem segment036_384 : Segment quarter 36 384 416 6680 :=
  Segment.checked 384 416 6680 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨45, [⟨0,51⟩]⟩, ⟨68, [⟨0,78⟩]⟩,
    ⟨86, [⟨0,98⟩]⟩, ⟨100, [⟨0,115⟩]⟩,
    ⟨112, [⟨0,129⟩]⟩, ⟨124, [⟨0,142⟩]⟩,
    ⟨134, [⟨0,154⟩]⟩, ⟨143, [⟨0,165⟩]⟩,
    ⟨152, [⟨0,175⟩]⟩, ⟨160, [⟨0,185⟩]⟩,
    ⟨168, [⟨0,194⟩]⟩, ⟨175, [⟨0,203⟩]⟩,
    ⟨182, [⟨0,212⟩]⟩, ⟨188, [⟨0,220⟩]⟩,
    ⟨194, [⟨0,228⟩]⟩, ⟨200, [⟨0,235⟩]⟩,
    ⟨205, [⟨0,243⟩]⟩, ⟨211, [⟨0,250⟩]⟩,
    ⟨215, [⟨0,257⟩]⟩,
    ⟨220, [⟨0,264⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_416 : Segment quarter 36 416 448 19288 :=
  Segment.checked 416 448 19288 [
    ⟨224, [⟨0,270⟩]⟩, ⟨228, [⟨0,277⟩]⟩,
    ⟨232, [⟨0,283⟩]⟩, ⟨235, [⟨0,289⟩]⟩,
    ⟨239, [⟨0,296⟩]⟩, ⟨242, [⟨0,301⟩]⟩,
    ⟨244, [⟨0,307⟩]⟩, ⟨247, [⟨0,313⟩]⟩,
    ⟨249, [⟨0,319⟩]⟩, ⟨251, [⟨0,324⟩]⟩,
    ⟨253, [⟨0,329⟩]⟩, ⟨255, [⟨0,335⟩]⟩,
    ⟨256, [⟨0,340⟩]⟩, ⟨257, [⟨0,345⟩]⟩,
    ⟨258, [⟨0,350⟩]⟩, ⟨259, [⟨0,355⟩]⟩,
    ⟨259, [⟨0,360⟩]⟩, ⟨260, [⟨0,364⟩]⟩,
    ⟨260, [⟨0,369⟩]⟩, ⟨259, [⟨0,374⟩]⟩,
    ⟨259, [⟨0,378⟩]⟩, ⟨258, [⟨0,383⟩]⟩,
    ⟨257, [⟨0,387⟩]⟩, ⟨256, [⟨0,391⟩]⟩,
    ⟨254, [⟨0,395⟩]⟩, ⟨253, [⟨0,399⟩]⟩,
    ⟨251, [⟨0,403⟩]⟩, ⟨249, [⟨0,407⟩]⟩,
    ⟨247, [⟨0,411⟩]⟩, ⟨245, [⟨0,415⟩]⟩,
    ⟨242, [⟨0,419⟩]⟩,
    ⟨240, [⟨0,422⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_448 : Segment quarter 36 448 480 20321 :=
  Segment.checked 448 480 20321 [
    ⟨237, [⟨0,426⟩]⟩, ⟨234, [⟨0,429⟩]⟩,
    ⟨231, [⟨0,433⟩]⟩, ⟨227, [⟨0,436⟩]⟩,
    ⟨224, [⟨0,439⟩]⟩, ⟨220, [⟨0,443⟩]⟩,
    ⟨217, [⟨0,446⟩]⟩, ⟨213, [⟨0,449⟩]⟩,
    ⟨208, [⟨0,452⟩]⟩, ⟨204, [⟨0,454⟩]⟩,
    ⟨200, [⟨0,457⟩]⟩, ⟨195, [⟨0,460⟩]⟩,
    ⟨190, [⟨0,463⟩]⟩, ⟨186, [⟨0,465⟩]⟩,
    ⟨181, [⟨0,468⟩]⟩, ⟨175, [⟨0,470⟩]⟩,
    ⟨170, [⟨0,473⟩]⟩, ⟨165, [⟨0,475⟩]⟩,
    ⟨159, [⟨0,477⟩]⟩, ⟨154, [⟨0,479⟩]⟩,
    ⟨148, [⟨0,481⟩]⟩, ⟨142, [⟨0,483⟩]⟩,
    ⟨136, [⟨0,485⟩]⟩, ⟨130, [⟨0,487⟩]⟩,
    ⟨123, [⟨0,489⟩]⟩, ⟨117, [⟨0,490⟩]⟩,
    ⟨111, [⟨0,492⟩]⟩, ⟨104, [⟨0,493⟩]⟩,
    ⟨97, [⟨0,495⟩]⟩, ⟨90, [⟨0,496⟩]⟩,
    ⟨83, [⟨0,497⟩]⟩,
    ⟨76, [⟨7,499⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment036_480 : Segment quarter 36 480 512 16442 :=
  Segment.checked 480 512 16442 [
    ⟨69, [⟨14,500⟩]⟩, ⟨61, [⟨18,501⟩]⟩,
    ⟨53, [⟨20,502⟩]⟩, ⟨45, [⟨21,503⟩]⟩,
    ⟨36, [⟨22,503⟩]⟩, ⟨26, [⟨23,504⟩]⟩,
    ⟨11, [⟨24,505⟩]⟩, ⟨0, [⟨24,505⟩]⟩,
    ⟨0, [⟨25,506⟩]⟩, ⟨0, [⟨27,506⟩]⟩,
    ⟨0, [⟨28,507⟩]⟩, ⟨0, [⟨31,507⟩]⟩,
    ⟨0, [⟨33,507⟩]⟩, ⟨0, [⟨36,507⟩]⟩,
    ⟨0, [⟨40,507⟩]⟩, ⟨0, [⟨44,507⟩]⟩,
    ⟨0, [⟨48,507⟩]⟩, ⟨0, [⟨52,506⟩]⟩,
    ⟨12, [⟨56,506⟩]⟩, ⟨26, [⟨60,505⟩]⟩,
    ⟨37, [⟨64,505⟩]⟩, ⟨46, [⟨0,4⟩, ⟨68,504⟩]⟩,
    ⟨54, [⟨0,23⟩, ⟨72,504⟩]⟩, ⟨62, [⟨0,32⟩, ⟨75,503⟩]⟩,
    ⟨70, [⟨0,41⟩, ⟨77,502⟩]⟩, ⟨77, [⟨0,49⟩, ⟨78,501⟩]⟩,
    ⟨84, [⟨0,57⟩, ⟨78,500⟩]⟩, ⟨92, [⟨0,69⟩, ⟨75,96⟩, ⟨96,499⟩]⟩,
    ⟨99, [⟨0,72⟩, ⟨72,96⟩, ⟨96,498⟩]⟩, ⟨106, [⟨0,72⟩, ⟨72,96⟩, ⟨96,497⟩]⟩,
    ⟨112, [⟨0,48⟩, ⟨48,96⟩, ⟨96,495⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,494⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row036 : Segment quarter 36 0 512 147449 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment036_000 segment036_032) (Segment.join segment036_064 segment036_096)) (Segment.join (Segment.join segment036_128 segment036_160) (Segment.join segment036_192 segment036_224))) (Segment.join (Segment.join (Segment.join segment036_256 segment036_288) (Segment.join segment036_320 segment036_352)) (Segment.join (Segment.join segment036_384 segment036_416) (Segment.join segment036_448 segment036_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_000 : Segment quarter 37 0 32 21355 :=
  Segment.checked 0 32 21355 [
    ⟨129, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩, ⟨135, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩,
    ⟨142, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩, ⟨148, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩,
    ⟨154, [⟨0,96⟩, ⟨96,192⟩, ⟨192,485⟩]⟩, ⟨160, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩,
    ⟨166, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩, ⟨172, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩,
    ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩, ⟨183, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩,
    ⟨189, [⟨0,96⟩, ⟨96,192⟩, ⟨192,473⟩]⟩, ⟨194, [⟨0,192⟩, ⟨192,471⟩]⟩,
    ⟨199, [⟨0,192⟩, ⟨192,468⟩]⟩, ⟨204, [⟨0,192⟩, ⟨192,466⟩]⟩,
    ⟨209, [⟨0,192⟩, ⟨192,463⟩]⟩, ⟨214, [⟨0,192⟩, ⟨192,461⟩]⟩,
    ⟨219, [⟨0,192⟩, ⟨192,458⟩]⟩, ⟨223, [⟨0,192⟩, ⟨192,456⟩]⟩,
    ⟨228, [⟨0,192⟩, ⟨192,453⟩]⟩, ⟨232, [⟨0,192⟩, ⟨192,450⟩]⟩,
    ⟨236, [⟨0,192⟩, ⟨192,447⟩]⟩, ⟨240, [⟨0,192⟩, ⟨192,444⟩]⟩,
    ⟨244, [⟨0,192⟩, ⟨192,441⟩]⟩, ⟨248, [⟨0,192⟩, ⟨192,438⟩]⟩,
    ⟨251, [⟨0,192⟩, ⟨192,435⟩]⟩, ⟨254, [⟨0,192⟩, ⟨192,432⟩]⟩,
    ⟨258, [⟨0,192⟩, ⟨192,429⟩]⟩, ⟨261, [⟨0,192⟩, ⟨192,426⟩]⟩,
    ⟨263, [⟨0,192⟩, ⟨192,422⟩]⟩, ⟨266, [⟨0,192⟩, ⟨192,419⟩]⟩,
    ⟨269, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,412⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_032 : Segment quarter 37 32 64 19641 :=
  Segment.checked 32 64 19641 [
    ⟨273, [⟨0,192⟩, ⟨192,408⟩]⟩, ⟨275, [⟨0,192⟩, ⟨192,404⟩]⟩,
    ⟨277, [⟨0,192⟩, ⟨192,401⟩]⟩, ⟨278, [⟨0,192⟩, ⟨192,397⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,393⟩]⟩, ⟨281, [⟨0,192⟩, ⟨192,389⟩]⟩,
    ⟨282, [⟨0,192⟩, ⟨192,385⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,381⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,377⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,373⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,369⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,365⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,360⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,356⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,352⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,347⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,342⟩]⟩, ⟨279, [⟨0,288⟩, ⟨288,338⟩]⟩,
    ⟨277, [⟨0,312⟩, ⟨312,333⟩]⟩, ⟨276, [⟨0,312⟩, ⟨312,328⟩]⟩,
    ⟨274, [⟨0,312⟩, ⟨312,324⟩]⟩, ⟨271, [⟨0,319⟩]⟩,
    ⟨269, [⟨0,314⟩]⟩, ⟨266, [⟨0,309⟩]⟩,
    ⟨264, [⟨0,304⟩]⟩, ⟨261, [⟨0,298⟩]⟩,
    ⟨257, [⟨0,293⟩]⟩, ⟨254, [⟨0,288⟩]⟩,
    ⟨250, [⟨0,282⟩]⟩, ⟨246, [⟨0,277⟩]⟩,
    ⟨242, [⟨0,271⟩]⟩,
    ⟨238, [⟨0,266⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_064 : Segment quarter 37 64 96 7858 :=
  Segment.checked 64 96 7858 [
    ⟨233, [⟨0,260⟩]⟩, ⟨229, [⟨0,254⟩]⟩,
    ⟨224, [⟨0,248⟩]⟩, ⟨219, [⟨0,241⟩]⟩,
    ⟨213, [⟨0,235⟩]⟩, ⟨207, [⟨0,228⟩]⟩,
    ⟨201, [⟨0,222⟩]⟩, ⟨195, [⟨0,215⟩]⟩,
    ⟨189, [⟨0,208⟩]⟩, ⟨182, [⟨0,200⟩]⟩,
    ⟨175, [⟨0,192⟩]⟩, ⟨167, [⟨0,184⟩]⟩,
    ⟨159, [⟨0,176⟩]⟩, ⟨151, [⟨0,167⟩]⟩,
    ⟨142, [⟨0,158⟩]⟩, ⟨133, [⟨0,148⟩]⟩,
    ⟨123, [⟨0,137⟩]⟩, ⟨112, [⟨0,126⟩]⟩,
    ⟨100, [⟨0,113⟩]⟩, ⟨87, [⟨0,98⟩]⟩,
    ⟨72, [⟨0,81⟩]⟩, ⟨53, [⟨0,59⟩]⟩,
    ⟨20, [⟨0,20⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨227,273⟩]⟩, ⟨0, [⟨214,283⟩]⟩,
    ⟨0, [⟨205,291⟩]⟩,
    ⟨0, [⟨196,297⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_096 : Segment quarter 37 96 128 7319 :=
  Segment.checked 96 128 7319 [
    ⟨0, [⟨189,302⟩]⟩, ⟨0, [⟨182,307⟩]⟩,
    ⟨0, [⟨175,311⟩]⟩, ⟨0, [⟨169,315⟩]⟩,
    ⟨0, [⟨163,318⟩]⟩, ⟨0, [⟨157,321⟩]⟩,
    ⟨0, [⟨151,324⟩]⟩, ⟨0, [⟨146,327⟩]⟩,
    ⟨0, [⟨140,329⟩]⟩, ⟨0, [⟨135,331⟩]⟩,
    ⟨0, [⟨130,333⟩]⟩, ⟨0, [⟨125,335⟩]⟩,
    ⟨0, [⟨120,337⟩]⟩, ⟨0, [⟨115,339⟩]⟩,
    ⟨0, [⟨110,340⟩]⟩, ⟨0, [⟨106,342⟩]⟩,
    ⟨0, [⟨101,343⟩]⟩, ⟨0, [⟨97,344⟩]⟩,
    ⟨0, [⟨92,345⟩]⟩, ⟨0, [⟨88,346⟩]⟩,
    ⟨0, [⟨84,347⟩]⟩, ⟨0, [⟨80,347⟩]⟩,
    ⟨0, [⟨76,348⟩]⟩, ⟨0, [⟨72,348⟩]⟩,
    ⟨0, [⟨68,348⟩]⟩, ⟨0, [⟨64,349⟩]⟩,
    ⟨0, [⟨60,349⟩]⟩, ⟨0, [⟨57,348⟩]⟩,
    ⟨0, [⟨53,348⟩]⟩, ⟨0, [⟨50,348⟩]⟩,
    ⟨0, [⟨46,347⟩]⟩,
    ⟨0, [⟨43,347⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_128 : Segment quarter 37 128 160 11007 :=
  Segment.checked 128 160 11007 [
    ⟨0, [⟨40,346⟩]⟩, ⟨0, [⟨37,345⟩]⟩,
    ⟨0, [⟨34,345⟩]⟩, ⟨0, [⟨31,344⟩]⟩,
    ⟨0, [⟨28,343⟩]⟩, ⟨0, [⟨25,341⟩]⟩,
    ⟨0, [⟨23,340⟩]⟩, ⟨0, [⟨20,339⟩]⟩,
    ⟨0, [⟨18,337⟩]⟩, ⟨0, [⟨16,336⟩]⟩,
    ⟨0, [⟨14,334⟩]⟩, ⟨0, [⟨12,332⟩]⟩,
    ⟨0, [⟨11,330⟩]⟩, ⟨0, [⟨10,328⟩]⟩,
    ⟨0, [⟨9,326⟩]⟩, ⟨0, [⟨8,324⟩]⟩,
    ⟨0, [⟨8,322⟩]⟩, ⟨0, [⟨8,319⟩]⟩,
    ⟨0, [⟨8,317⟩]⟩, ⟨38, [⟨8,314⟩]⟩,
    ⟨55, [⟨8,311⟩]⟩, ⟨67, [⟨8,308⟩]⟩,
    ⟨77, [⟨7,305⟩]⟩, ⟨86, [⟨6,302⟩]⟩,
    ⟨93, [⟨3,299⟩]⟩, ⟨100, [⟨0,296⟩]⟩,
    ⟨106, [⟨0,292⟩]⟩, ⟨112, [⟨0,289⟩]⟩,
    ⟨117, [⟨0,285⟩]⟩, ⟨121, [⟨0,281⟩]⟩,
    ⟨126, [⟨0,277⟩]⟩,
    ⟨129, [⟨0,273⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_160 : Segment quarter 37 160 192 8843 :=
  Segment.checked 160 192 8843 [
    ⟨132, [⟨0,269⟩]⟩, ⟨135, [⟨0,265⟩]⟩,
    ⟨138, [⟨0,260⟩]⟩, ⟨140, [⟨0,256⟩]⟩,
    ⟨142, [⟨0,251⟩]⟩, ⟨144, [⟨0,246⟩]⟩,
    ⟨145, [⟨0,241⟩]⟩, ⟨146, [⟨0,236⟩]⟩,
    ⟨146, [⟨0,231⟩]⟩, ⟨146, [⟨0,225⟩]⟩,
    ⟨146, [⟨0,220⟩]⟩, ⟨145, [⟨0,214⟩]⟩,
    ⟨143, [⟨0,208⟩]⟩, ⟨142, [⟨0,201⟩]⟩,
    ⟨140, [⟨0,195⟩]⟩, ⟨137, [⟨0,188⟩]⟩,
    ⟨134, [⟨0,181⟩]⟩, ⟨131, [⟨0,174⟩]⟩,
    ⟨127, [⟨0,166⟩]⟩, ⟨122, [⟨0,158⟩]⟩,
    ⟨117, [⟨0,149⟩]⟩, ⟨112, [⟨0,140⟩]⟩,
    ⟨105, [⟨0,130⟩]⟩, ⟨98, [⟨0,120⟩]⟩,
    ⟨90, [⟨0,108⟩]⟩, ⟨80, [⟨0,95⟩]⟩,
    ⟨69, [⟨0,80⟩]⟩, ⟨54, [⟨0,62⟩]⟩,
    ⟨33, [⟨0,35⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_192 : Segment quarter 37 192 224 0 :=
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
theorem segment037_224 : Segment quarter 37 224 256 0 :=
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
theorem segment037_256 : Segment quarter 37 256 288 0 :=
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
theorem segment037_288 : Segment quarter 37 288 320 4862 :=
  Segment.checked 288 320 4862 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨25, [⟨0,5⟩]⟩,
    ⟨41, [⟨0,42⟩]⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨59, [⟨0,71⟩]⟩, ⟨65, [⟨0,82⟩]⟩,
    ⟨70, [⟨0,91⟩]⟩, ⟨74, [⟨0,99⟩]⟩,
    ⟨77, [⟨0,107⟩]⟩, ⟨80, [⟨0,114⟩]⟩,
    ⟨81, [⟨0,121⟩]⟩, ⟨82, [⟨0,127⟩]⟩,
    ⟨82, [⟨0,133⟩]⟩, ⟨81, [⟨0,138⟩]⟩,
    ⟨79, [⟨0,143⟩]⟩, ⟨77, [⟨0,148⟩]⟩,
    ⟨74, [⟨6,153⟩]⟩, ⟨70, [⟨9,158⟩]⟩,
    ⟨66, [⟨10,162⟩]⟩, ⟨60, [⟨11,166⟩]⟩,
    ⟨53, [⟨11,170⟩]⟩, ⟨44, [⟨12,173⟩]⟩,
    ⟨31, [⟨12,177⟩]⟩, ⟨0, [⟨11,180⟩]⟩,
    ⟨0, [⟨11,183⟩]⟩, ⟨0, [⟨11,186⟩]⟩,
    ⟨0, [⟨11,189⟩]⟩,
    ⟨0, [⟨12,191⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_320 : Segment quarter 37 320 352 3656 :=
  Segment.checked 320 352 3656 [
    ⟨0, [⟨13,194⟩]⟩, ⟨0, [⟨14,196⟩]⟩,
    ⟨0, [⟨16,198⟩]⟩, ⟨0, [⟨18,200⟩]⟩,
    ⟨0, [⟨20,202⟩]⟩, ⟨0, [⟨23,203⟩]⟩,
    ⟨0, [⟨26,205⟩]⟩, ⟨0, [⟨29,206⟩]⟩,
    ⟨0, [⟨32,207⟩]⟩, ⟨0, [⟨36,208⟩]⟩,
    ⟨0, [⟨39,208⟩]⟩, ⟨0, [⟨43,209⟩]⟩,
    ⟨0, [⟨48,209⟩]⟩, ⟨0, [⟨52,209⟩]⟩,
    ⟨0, [⟨57,208⟩]⟩, ⟨0, [⟨62,208⟩]⟩,
    ⟨0, [⟨67,207⟩]⟩, ⟨0, [⟨73,205⟩]⟩,
    ⟨0, [⟨78,203⟩]⟩, ⟨0, [⟨85,201⟩]⟩,
    ⟨0, [⟨92,199⟩]⟩, ⟨0, [⟨99,195⟩]⟩,
    ⟨0, [⟨108,191⟩]⟩, ⟨0, [⟨117,185⟩]⟩,
    ⟨0, [⟨130,177⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_352 : Segment quarter 37 352 384 0 :=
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
theorem segment037_384 : Segment quarter 37 384 416 6893 :=
  Segment.checked 384 416 6893 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨22, [⟨0,23⟩]⟩,
    ⟨56, [⟨0,63⟩]⟩, ⟨76, [⟨0,87⟩]⟩,
    ⟨92, [⟨0,105⟩]⟩, ⟨105, [⟨0,121⟩]⟩,
    ⟨117, [⟨0,134⟩]⟩, ⟨128, [⟨0,147⟩]⟩,
    ⟨138, [⟨0,158⟩]⟩, ⟨147, [⟨0,169⟩]⟩,
    ⟨155, [⟨0,179⟩]⟩, ⟨163, [⟨0,189⟩]⟩,
    ⟨171, [⟨0,198⟩]⟩, ⟨178, [⟨0,207⟩]⟩,
    ⟨184, [⟨0,215⟩]⟩, ⟨191, [⟨0,223⟩]⟩,
    ⟨197, [⟨0,231⟩]⟩, ⟨202, [⟨0,239⟩]⟩,
    ⟨207, [⟨0,246⟩]⟩, ⟨212, [⟨0,253⟩]⟩,
    ⟨217, [⟨0,260⟩]⟩,
    ⟨221, [⟨0,267⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_416 : Segment quarter 37 416 448 19353 :=
  Segment.checked 416 448 19353 [
    ⟨226, [⟨0,273⟩]⟩, ⟨229, [⟨0,280⟩]⟩,
    ⟨233, [⟨0,286⟩]⟩, ⟨236, [⟨0,292⟩]⟩,
    ⟨240, [⟨0,298⟩]⟩, ⟨243, [⟨0,304⟩]⟩,
    ⟨245, [⟨0,310⟩]⟩, ⟨248, [⟨0,315⟩]⟩,
    ⟨250, [⟨0,321⟩]⟩, ⟨252, [⟨0,326⟩]⟩,
    ⟨254, [⟨0,332⟩]⟩, ⟨255, [⟨0,337⟩]⟩,
    ⟨256, [⟨0,342⟩]⟩, ⟨257, [⟨0,347⟩]⟩,
    ⟨258, [⟨0,352⟩]⟩, ⟨259, [⟨0,357⟩]⟩,
    ⟨259, [⟨0,362⟩]⟩, ⟨259, [⟨0,366⟩]⟩,
    ⟨259, [⟨0,371⟩]⟩, ⟨259, [⟨0,376⟩]⟩,
    ⟨258, [⟨0,380⟩]⟩, ⟨257, [⟨0,384⟩]⟩,
    ⟨256, [⟨0,389⟩]⟩, ⟨255, [⟨0,393⟩]⟩,
    ⟨253, [⟨0,397⟩]⟩, ⟨252, [⟨0,401⟩]⟩,
    ⟨250, [⟨0,405⟩]⟩, ⟨248, [⟨0,409⟩]⟩,
    ⟨246, [⟨0,413⟩]⟩, ⟨243, [⟨0,417⟩]⟩,
    ⟨241, [⟨0,420⟩]⟩,
    ⟨238, [⟨0,424⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_448 : Segment quarter 37 448 480 20246 :=
  Segment.checked 448 480 20246 [
    ⟨235, [⟨0,427⟩]⟩, ⟨232, [⟨0,431⟩]⟩,
    ⟨229, [⟨0,434⟩]⟩, ⟨225, [⟨0,437⟩]⟩,
    ⟨222, [⟨0,441⟩]⟩, ⟨218, [⟨0,444⟩]⟩,
    ⟨214, [⟨0,447⟩]⟩, ⟨210, [⟨0,450⟩]⟩,
    ⟨206, [⟨0,453⟩]⟩, ⟨202, [⟨0,456⟩]⟩,
    ⟨197, [⟨0,458⟩]⟩, ⟨192, [⟨0,461⟩]⟩,
    ⟨188, [⟨0,464⟩]⟩, ⟨183, [⟨0,466⟩]⟩,
    ⟨178, [⟨0,469⟩]⟩, ⟨172, [⟨0,471⟩]⟩,
    ⟨167, [⟨0,473⟩]⟩, ⟨162, [⟨0,476⟩]⟩,
    ⟨156, [⟨0,478⟩]⟩, ⟨150, [⟨0,480⟩]⟩,
    ⟨144, [⟨0,482⟩]⟩, ⟨138, [⟨0,484⟩]⟩,
    ⟨132, [⟨0,486⟩]⟩, ⟨126, [⟨0,487⟩]⟩,
    ⟨120, [⟨0,489⟩]⟩, ⟨113, [⟨0,491⟩]⟩,
    ⟨107, [⟨0,492⟩]⟩, ⟨100, [⟨0,494⟩]⟩,
    ⟨93, [⟨0,495⟩]⟩, ⟨86, [⟨0,497⟩]⟩,
    ⟨79, [⟨0,498⟩]⟩,
    ⟨72, [⟨12,499⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment037_480 : Segment quarter 37 480 512 16447 :=
  Segment.checked 480 512 16447 [
    ⟨64, [⟨16,500⟩]⟩, ⟨57, [⟨19,501⟩]⟩,
    ⟨48, [⟨20,502⟩]⟩, ⟨40, [⟨21,503⟩]⟩,
    ⟨30, [⟨22,504⟩]⟩, ⟨17, [⟨23,504⟩]⟩,
    ⟨0, [⟨24,505⟩]⟩, ⟨0, [⟨24,505⟩]⟩,
    ⟨0, [⟨26,506⟩]⟩, ⟨0, [⟨27,506⟩]⟩,
    ⟨0, [⟨29,506⟩]⟩, ⟨0, [⟨32,507⟩]⟩,
    ⟨0, [⟨34,507⟩]⟩, ⟨0, [⟨38,507⟩]⟩,
    ⟨0, [⟨41,507⟩]⟩, ⟨0, [⟨45,506⟩]⟩,
    ⟨0, [⟨50,506⟩]⟩, ⟨0, [⟨54,506⟩]⟩,
    ⟨19, [⟨58,505⟩]⟩, ⟨31, [⟨63,505⟩]⟩,
    ⟨41, [⟨67,504⟩]⟩, ⟨49, [⟨0,16⟩, ⟨70,504⟩]⟩,
    ⟨58, [⟨0,28⟩, ⟨74,503⟩]⟩, ⟨66, [⟨0,37⟩, ⟨76,502⟩]⟩,
    ⟨73, [⟨0,45⟩, ⟨78,501⟩]⟩, ⟨81, [⟨0,53⟩, ⟨79,500⟩]⟩,
    ⟨88, [⟨0,62⟩, ⟨79,499⟩]⟩, ⟨95, [⟨0,72⟩, ⟨72,84⟩, ⟨84,498⟩]⟩,
    ⟨102, [⟨0,72⟩, ⟨72,96⟩, ⟨96,497⟩]⟩, ⟨109, [⟨0,48⟩, ⟨48,96⟩, ⟨96,496⟩]⟩,
    ⟨116, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,493⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row037 : Segment quarter 37 0 512 147480 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment037_000 segment037_032) (Segment.join segment037_064 segment037_096)) (Segment.join (Segment.join segment037_128 segment037_160) (Segment.join segment037_192 segment037_224))) (Segment.join (Segment.join (Segment.join segment037_256 segment037_288) (Segment.join segment037_320 segment037_352)) (Segment.join (Segment.join segment037_384 segment037_416) (Segment.join segment037_448 segment037_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_000 : Segment quarter 38 0 32 21384 :=
  Segment.checked 0 32 21384 [
    ⟨132, [⟨0,96⟩, ⟨96,192⟩, ⟨192,490⟩]⟩, ⟨139, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩,
    ⟨145, [⟨0,96⟩, ⟨96,192⟩, ⟨192,487⟩]⟩, ⟨151, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩,
    ⟨157, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩, ⟨163, [⟨0,96⟩, ⟨96,192⟩, ⟨192,482⟩]⟩,
    ⟨169, [⟨0,96⟩, ⟨96,192⟩, ⟨192,480⟩]⟩, ⟨175, [⟨0,96⟩, ⟨96,192⟩, ⟨192,478⟩]⟩,
    ⟨181, [⟨0,96⟩, ⟨96,192⟩, ⟨192,476⟩]⟩, ⟨186, [⟨0,96⟩, ⟨96,192⟩, ⟨192,474⟩]⟩,
    ⟨192, [⟨0,192⟩, ⟨192,471⟩]⟩, ⟨197, [⟨0,192⟩, ⟨192,469⟩]⟩,
    ⟨202, [⟨0,192⟩, ⟨192,467⟩]⟩, ⟨207, [⟨0,192⟩, ⟨192,464⟩]⟩,
    ⟨212, [⟨0,192⟩, ⟨192,462⟩]⟩, ⟨217, [⟨0,192⟩, ⟨192,459⟩]⟩,
    ⟨221, [⟨0,192⟩, ⟨192,457⟩]⟩, ⟨226, [⟨0,192⟩, ⟨192,454⟩]⟩,
    ⟨230, [⟨0,192⟩, ⟨192,451⟩]⟩, ⟨234, [⟨0,192⟩, ⟨192,448⟩]⟩,
    ⟨238, [⟨0,192⟩, ⟨192,446⟩]⟩, ⟨242, [⟨0,192⟩, ⟨192,443⟩]⟩,
    ⟨246, [⟨0,192⟩, ⟨192,440⟩]⟩, ⟨250, [⟨0,192⟩, ⟨192,437⟩]⟩,
    ⟨253, [⟨0,192⟩, ⟨192,433⟩]⟩, ⟨256, [⟨0,192⟩, ⟨192,430⟩]⟩,
    ⟨259, [⟨0,192⟩, ⟨192,427⟩]⟩, ⟨262, [⟨0,192⟩, ⟨192,424⟩]⟩,
    ⟨265, [⟨0,192⟩, ⟨192,420⟩]⟩, ⟨267, [⟨0,192⟩, ⟨192,417⟩]⟩,
    ⟨270, [⟨0,192⟩, ⟨192,413⟩]⟩,
    ⟨272, [⟨0,192⟩, ⟨192,410⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_032 : Segment quarter 38 32 64 19555 :=
  Segment.checked 32 64 19555 [
    ⟨274, [⟨0,192⟩, ⟨192,406⟩]⟩, ⟨276, [⟨0,192⟩, ⟨192,402⟩]⟩,
    ⟨278, [⟨0,192⟩, ⟨192,399⟩]⟩, ⟨279, [⟨0,192⟩, ⟨192,395⟩]⟩,
    ⟨280, [⟨0,192⟩, ⟨192,391⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,387⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,383⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,379⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,375⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,371⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,367⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,362⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,358⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,354⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,349⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,345⟩]⟩,
    ⟨280, [⟨0,288⟩, ⟨288,340⟩]⟩, ⟨278, [⟨0,312⟩, ⟨312,335⟩]⟩,
    ⟨277, [⟨0,312⟩, ⟨312,331⟩]⟩, ⟨275, [⟨0,312⟩, ⟨312,326⟩]⟩,
    ⟨273, [⟨0,321⟩]⟩, ⟨270, [⟨0,316⟩]⟩,
    ⟨268, [⟨0,311⟩]⟩, ⟨265, [⟨0,306⟩]⟩,
    ⟨262, [⟨0,301⟩]⟩, ⟨259, [⟨0,296⟩]⟩,
    ⟨256, [⟨0,291⟩]⟩, ⟨252, [⟨0,285⟩]⟩,
    ⟨249, [⟨0,280⟩]⟩, ⟨245, [⟨0,274⟩]⟩,
    ⟨241, [⟨0,269⟩]⟩,
    ⟨236, [⟨0,263⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_064 : Segment quarter 38 64 96 7754 :=
  Segment.checked 64 96 7754 [
    ⟨232, [⟨0,257⟩]⟩, ⟨227, [⟨0,251⟩]⟩,
    ⟨222, [⟨0,245⟩]⟩, ⟨216, [⟨0,238⟩]⟩,
    ⟨211, [⟨0,232⟩]⟩, ⟨205, [⟨0,225⟩]⟩,
    ⟨199, [⟨0,219⟩]⟩, ⟨193, [⟨0,212⟩]⟩,
    ⟨186, [⟨0,204⟩]⟩, ⟨179, [⟨0,197⟩]⟩,
    ⟨172, [⟨0,189⟩]⟩, ⟨164, [⟨0,181⟩]⟩,
    ⟨156, [⟨0,172⟩]⟩, ⟨148, [⟨0,163⟩]⟩,
    ⟨139, [⟨0,154⟩]⟩, ⟨129, [⟨0,143⟩]⟩,
    ⟨119, [⟨0,132⟩]⟩, ⟨108, [⟨0,120⟩]⟩,
    ⟨95, [⟨0,107⟩]⟩, ⟨81, [⟨0,91⟩]⟩,
    ⟨65, [⟨0,73⟩]⟩, ⟨43, [⟨0,47⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, [⟨228,274⟩]⟩,
    ⟨0, [⟨216,284⟩]⟩, ⟨0, [⟨206,292⟩]⟩,
    ⟨0, [⟨198,298⟩]⟩,
    ⟨0, [⟨190,303⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_096 : Segment quarter 38 96 128 7517 :=
  Segment.checked 96 128 7517 [
    ⟨0, [⟨183,308⟩]⟩, ⟨0, [⟨176,312⟩]⟩,
    ⟨0, [⟨170,315⟩]⟩, ⟨0, [⟨164,319⟩]⟩,
    ⟨0, [⟨158,322⟩]⟩, ⟨0, [⟨152,325⟩]⟩,
    ⟨0, [⟨147,328⟩]⟩, ⟨0, [⟨142,330⟩]⟩,
    ⟨0, [⟨136,332⟩]⟩, ⟨0, [⟨131,335⟩]⟩,
    ⟨0, [⟨126,336⟩]⟩, ⟨0, [⟨121,338⟩]⟩,
    ⟨0, [⟨116,340⟩]⟩, ⟨0, [⟨112,341⟩]⟩,
    ⟨0, [⟨107,343⟩]⟩, ⟨0, [⟨103,344⟩]⟩,
    ⟨0, [⟨98,345⟩]⟩, ⟨0, [⟨94,346⟩]⟩,
    ⟨0, [⟨89,347⟩]⟩, ⟨0, [⟨85,348⟩]⟩,
    ⟨0, [⟨81,349⟩]⟩, ⟨0, [⟨77,349⟩]⟩,
    ⟨0, [⟨73,350⟩]⟩, ⟨0, [⟨69,350⟩]⟩,
    ⟨0, [⟨65,350⟩]⟩, ⟨0, [⟨61,350⟩]⟩,
    ⟨0, [⟨58,350⟩]⟩, ⟨0, [⟨54,350⟩]⟩,
    ⟨0, [⟨51,350⟩]⟩, ⟨0, [⟨47,349⟩]⟩,
    ⟨0, [⟨44,349⟩]⟩,
    ⟨0, [⟨41,348⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_128 : Segment quarter 38 128 160 11137 :=
  Segment.checked 128 160 11137 [
    ⟨0, [⟨38,347⟩]⟩, ⟨0, [⟨35,346⟩]⟩,
    ⟨0, [⟨32,345⟩]⟩, ⟨0, [⟨29,344⟩]⟩,
    ⟨0, [⟨26,343⟩]⟩, ⟨0, [⟨23,342⟩]⟩,
    ⟨0, [⟨21,341⟩]⟩, ⟨0, [⟨19,339⟩]⟩,
    ⟨0, [⟨17,338⟩]⟩, ⟨0, [⟨15,336⟩]⟩,
    ⟨0, [⟨13,334⟩]⟩, ⟨0, [⟨11,333⟩]⟩,
    ⟨0, [⟨10,331⟩]⟩, ⟨0, [⟨9,329⟩]⟩,
    ⟨0, [⟨8,326⟩]⟩, ⟨0, [⟨8,324⟩]⟩,
    ⟨0, [⟨8,322⟩]⟩, ⟨0, [⟨8,319⟩]⟩,
    ⟨31, [⟨8,317⟩]⟩, ⟨50, [⟨8,314⟩]⟩,
    ⟨63, [⟨8,311⟩]⟩, ⟨74, [⟨7,308⟩]⟩,
    ⟨83, [⟨6,305⟩]⟩, ⟨91, [⟨4,302⟩]⟩,
    ⟨98, [⟨0,299⟩]⟩, ⟨105, [⟨0,295⟩]⟩,
    ⟨110, [⟨0,292⟩]⟩, ⟨116, [⟨0,288⟩]⟩,
    ⟨120, [⟨0,284⟩]⟩, ⟨125, [⟨0,280⟩]⟩,
    ⟨128, [⟨0,276⟩]⟩,
    ⟨132, [⟨0,272⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_160 : Segment quarter 38 160 192 8717 :=
  Segment.checked 160 192 8717 [
    ⟨135, [⟨0,268⟩]⟩, ⟨138, [⟨0,264⟩]⟩,
    ⟨140, [⟨0,259⟩]⟩, ⟨142, [⟨0,255⟩]⟩,
    ⟨144, [⟨0,250⟩]⟩, ⟨145, [⟨0,245⟩]⟩,
    ⟨146, [⟨0,240⟩]⟩, ⟨147, [⟨0,235⟩]⟩,
    ⟨147, [⟨0,229⟩]⟩, ⟨147, [⟨0,224⟩]⟩,
    ⟨146, [⟨0,218⟩]⟩, ⟨145, [⟨0,212⟩]⟩,
    ⟨143, [⟨0,206⟩]⟩, ⟨141, [⟨0,199⟩]⟩,
    ⟨139, [⟨0,193⟩]⟩, ⟨136, [⟨0,186⟩]⟩,
    ⟨133, [⟨0,179⟩]⟩, ⟨130, [⟨0,171⟩]⟩,
    ⟨125, [⟨0,163⟩]⟩, ⟨121, [⟨0,155⟩]⟩,
    ⟨115, [⟨0,146⟩]⟩, ⟨110, [⟨0,137⟩]⟩,
    ⟨103, [⟨0,127⟩]⟩, ⟨95, [⟨0,116⟩]⟩,
    ⟨86, [⟨0,104⟩]⟩, ⟨76, [⟨0,90⟩]⟩,
    ⟨64, [⟨0,74⟩]⟩, ⟨47, [⟨0,53⟩]⟩,
    ⟨18, [⟨0,15⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_192 : Segment quarter 38 192 224 0 :=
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
theorem segment038_224 : Segment quarter 38 224 256 0 :=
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
theorem segment038_256 : Segment quarter 38 256 288 0 :=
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
theorem segment038_288 : Segment quarter 38 288 320 4883 :=
  Segment.checked 288 320 4883 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨32, [⟨0,26⟩]⟩,
    ⟨45, [⟨0,49⟩]⟩, ⟨54, [⟨0,63⟩]⟩,
    ⟨61, [⟨0,75⟩]⟩, ⟨67, [⟨0,85⟩]⟩,
    ⟨71, [⟨0,94⟩]⟩, ⟨75, [⟨0,102⟩]⟩,
    ⟨78, [⟨0,109⟩]⟩, ⟨80, [⟨0,116⟩]⟩,
    ⟨81, [⟨0,123⟩]⟩, ⟨81, [⟨0,129⟩]⟩,
    ⟨81, [⟨0,134⟩]⟩, ⟨79, [⟨0,140⟩]⟩,
    ⟨77, [⟨0,145⟩]⟩, ⟨75, [⟨5,149⟩]⟩,
    ⟨71, [⟨8,154⟩]⟩, ⟨67, [⟨10,158⟩]⟩,
    ⟨62, [⟨11,163⟩]⟩, ⟨55, [⟨11,166⟩]⟩,
    ⟨47, [⟨12,170⟩]⟩, ⟨36, [⟨12,174⟩]⟩,
    ⟨17, [⟨12,177⟩]⟩, ⟨0, [⟨11,180⟩]⟩,
    ⟨0, [⟨11,183⟩]⟩, ⟨0, [⟨11,186⟩]⟩,
    ⟨0, [⟨12,189⟩]⟩,
    ⟨0, [⟨13,191⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_320 : Segment quarter 38 320 352 3448 :=
  Segment.checked 320 352 3448 [
    ⟨0, [⟨14,193⟩]⟩, ⟨0, [⟨15,195⟩]⟩,
    ⟨0, [⟨17,197⟩]⟩, ⟨0, [⟨19,199⟩]⟩,
    ⟨0, [⟨22,201⟩]⟩, ⟨0, [⟨25,202⟩]⟩,
    ⟨0, [⟨28,203⟩]⟩, ⟨0, [⟨31,204⟩]⟩,
    ⟨0, [⟨35,205⟩]⟩, ⟨0, [⟨38,206⟩]⟩,
    ⟨0, [⟨42,206⟩]⟩, ⟨0, [⟨46,207⟩]⟩,
    ⟨0, [⟨51,207⟩]⟩, ⟨0, [⟨56,206⟩]⟩,
    ⟨0, [⟨60,206⟩]⟩, ⟨0, [⟨66,205⟩]⟩,
    ⟨0, [⟨71,203⟩]⟩, ⟨0, [⟨77,202⟩]⟩,
    ⟨0, [⟨83,199⟩]⟩, ⟨0, [⟨90,197⟩]⟩,
    ⟨0, [⟨98,193⟩]⟩, ⟨0, [⟨106,189⟩]⟩,
    ⟨0, [⟨116,183⟩]⟩, ⟨0, [⟨129,175⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_352 : Segment quarter 38 352 384 0 :=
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
theorem segment038_384 : Segment quarter 38 384 416 7090 :=
  Segment.checked 384 416 7090 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨39, [⟨0,44⟩]⟩,
    ⟨65, [⟨0,74⟩]⟩, ⟨83, [⟨0,95⟩]⟩,
    ⟨97, [⟨0,112⟩]⟩, ⟨110, [⟨0,126⟩]⟩,
    ⟨122, [⟨0,140⟩]⟩, ⟨132, [⟨0,152⟩]⟩,
    ⟨141, [⟨0,163⟩]⟩, ⟨150, [⟨0,173⟩]⟩,
    ⟨159, [⟨0,183⟩]⟩, ⟨166, [⟨0,193⟩]⟩,
    ⟨174, [⟨0,202⟩]⟩, ⟨180, [⟨0,210⟩]⟩,
    ⟨187, [⟨0,218⟩]⟩, ⟨193, [⟨0,226⟩]⟩,
    ⟨199, [⟨0,234⟩]⟩, ⟨204, [⟨0,242⟩]⟩,
    ⟨209, [⟨0,249⟩]⟩, ⟨214, [⟨0,256⟩]⟩,
    ⟨219, [⟨0,263⟩]⟩,
    ⟨223, [⟨0,269⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_416 : Segment quarter 38 416 448 19406 :=
  Segment.checked 416 448 19406 [
    ⟨227, [⟨0,276⟩]⟩, ⟨231, [⟨0,282⟩]⟩,
    ⟨234, [⟨0,288⟩]⟩, ⟨238, [⟨0,295⟩]⟩,
    ⟨241, [⟨0,301⟩]⟩, ⟨243, [⟨0,306⟩]⟩,
    ⟨246, [⟨0,312⟩]⟩, ⟨248, [⟨0,318⟩]⟩,
    ⟨250, [⟨0,323⟩]⟩, ⟨252, [⟨0,329⟩]⟩,
    ⟨254, [⟨0,334⟩]⟩, ⟨255, [⟨0,339⟩]⟩,
    ⟨257, [⟨0,344⟩]⟩, ⟨257, [⟨0,349⟩]⟩,
    ⟨258, [⟨0,354⟩]⟩, ⟨259, [⟨0,359⟩]⟩,
    ⟨259, [⟨0,364⟩]⟩, ⟨259, [⟨0,368⟩]⟩,
    ⟨258, [⟨0,373⟩]⟩, ⟨258, [⟨0,377⟩]⟩,
    ⟨257, [⟨0,382⟩]⟩, ⟨256, [⟨0,386⟩]⟩,
    ⟨255, [⟨0,390⟩]⟩, ⟨254, [⟨0,395⟩]⟩,
    ⟨252, [⟨0,399⟩]⟩, ⟨250, [⟨0,403⟩]⟩,
    ⟨248, [⟨0,407⟩]⟩, ⟨246, [⟨0,411⟩]⟩,
    ⟨244, [⟨0,414⟩]⟩, ⟨242, [⟨0,418⟩]⟩,
    ⟨239, [⟨0,422⟩]⟩,
    ⟨236, [⟨0,425⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_448 : Segment quarter 38 448 480 20167 :=
  Segment.checked 448 480 20167 [
    ⟨233, [⟨0,429⟩]⟩, ⟨230, [⟨0,432⟩]⟩,
    ⟨227, [⟨0,436⟩]⟩, ⟨223, [⟨0,439⟩]⟩,
    ⟨220, [⟨0,442⟩]⟩, ⟨216, [⟨0,445⟩]⟩,
    ⟨212, [⟨0,448⟩]⟩, ⟨208, [⟨0,451⟩]⟩,
    ⟨203, [⟨0,454⟩]⟩, ⟨199, [⟨0,457⟩]⟩,
    ⟨194, [⟨0,460⟩]⟩, ⟨190, [⟨0,462⟩]⟩,
    ⟨185, [⟨0,465⟩]⟩, ⟨180, [⟨0,467⟩]⟩,
    ⟨175, [⟨0,470⟩]⟩, ⟨169, [⟨0,472⟩]⟩,
    ⟨164, [⟨0,474⟩]⟩, ⟨158, [⟨0,477⟩]⟩,
    ⟨153, [⟨0,479⟩]⟩, ⟨147, [⟨0,481⟩]⟩,
    ⟨141, [⟨0,483⟩]⟩, ⟨135, [⟨0,485⟩]⟩,
    ⟨129, [⟨0,486⟩]⟩, ⟨122, [⟨0,488⟩]⟩,
    ⟨116, [⟨0,490⟩]⟩, ⟨110, [⟨0,491⟩]⟩,
    ⟨103, [⟨0,493⟩]⟩, ⟨96, [⟨0,494⟩]⟩,
    ⟨89, [⟨0,496⟩]⟩, ⟨82, [⟨0,497⟩]⟩,
    ⟨75, [⟨9,498⟩]⟩,
    ⟨67, [⟨15,499⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment038_480 : Segment quarter 38 480 512 16447 :=
  Segment.checked 480 512 16447 [
    ⟨60, [⟨18,500⟩]⟩, ⟨52, [⟨20,501⟩]⟩,
    ⟨43, [⟨21,502⟩]⟩, ⟨34, [⟨21,503⟩]⟩,
    ⟨22, [⟨22,504⟩]⟩, ⟨0, [⟨23,504⟩]⟩,
    ⟨0, [⟨24,505⟩]⟩, ⟨0, [⟨25,505⟩]⟩,
    ⟨0, [⟨26,506⟩]⟩, ⟨0, [⟨28,506⟩]⟩,
    ⟨0, [⟨30,506⟩]⟩, ⟨0, [⟨33,506⟩]⟩,
    ⟨0, [⟨36,507⟩]⟩, ⟨0, [⟨39,506⟩]⟩,
    ⟨0, [⟨43,506⟩]⟩, ⟨0, [⟨47,506⟩]⟩,
    ⟨0, [⟨52,506⟩]⟩, ⟨8, [⟨56,505⟩]⟩,
    ⟨25, [⟨60,505⟩]⟩, ⟨35, [⟨65,504⟩]⟩,
    ⟨45, [⟨0,6⟩, ⟨69,504⟩]⟩, ⟨53, [⟨0,23⟩, ⟨72,503⟩]⟩,
    ⟨61, [⟨0,33⟩, ⟨76,502⟩]⟩, ⟨69, [⟨0,41⟩, ⟨78,501⟩]⟩,
    ⟨77, [⟨0,49⟩, ⟨80,501⟩]⟩, ⟨84, [⟨0,57⟩, ⟨80,500⟩]⟩,
    ⟨91, [⟨0,67⟩, ⟨79,96⟩, ⟨96,498⟩]⟩, ⟨98, [⟨0,72⟩, ⟨72,84⟩, ⟨84,497⟩]⟩,
    ⟨105, [⟨0,72⟩, ⟨72,96⟩, ⟨96,496⟩]⟩, ⟨112, [⟨0,48⟩, ⟨48,96⟩, ⟨96,495⟩]⟩,
    ⟨119, [⟨0,96⟩, ⟨96,493⟩]⟩,
    ⟨126, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row038 : Segment quarter 38 0 512 147505 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment038_000 segment038_032) (Segment.join segment038_064 segment038_096)) (Segment.join (Segment.join segment038_128 segment038_160) (Segment.join segment038_192 segment038_224))) (Segment.join (Segment.join (Segment.join segment038_256 segment038_288) (Segment.join segment038_320 segment038_352)) (Segment.join (Segment.join segment038_384 segment038_416) (Segment.join segment038_448 segment038_480))))

end EHP.Certificates.QuinticPaired

namespace EHP.Certificates.QuinticPaired


set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_000 : Segment quarter 39 0 32 21410 :=
  Segment.checked 0 32 21410 [
    ⟨135, [⟨0,96⟩, ⟨96,192⟩, ⟨192,489⟩]⟩, ⟨142, [⟨0,96⟩, ⟨96,192⟩, ⟨192,488⟩]⟩,
    ⟨148, [⟨0,96⟩, ⟨96,192⟩, ⟨192,486⟩]⟩, ⟨154, [⟨0,96⟩, ⟨96,192⟩, ⟨192,484⟩]⟩,
    ⟨160, [⟨0,96⟩, ⟨96,192⟩, ⟨192,483⟩]⟩, ⟨166, [⟨0,96⟩, ⟨96,192⟩, ⟨192,481⟩]⟩,
    ⟨172, [⟨0,96⟩, ⟨96,192⟩, ⟨192,479⟩]⟩, ⟨178, [⟨0,96⟩, ⟨96,192⟩, ⟨192,477⟩]⟩,
    ⟨184, [⟨0,96⟩, ⟨96,192⟩, ⟨192,475⟩]⟩, ⟨189, [⟨0,96⟩, ⟨96,192⟩, ⟨192,472⟩]⟩,
    ⟨194, [⟨0,192⟩, ⟨192,470⟩]⟩, ⟨200, [⟨0,192⟩, ⟨192,468⟩]⟩,
    ⟨205, [⟨0,192⟩, ⟨192,465⟩]⟩, ⟨210, [⟨0,192⟩, ⟨192,463⟩]⟩,
    ⟨214, [⟨0,192⟩, ⟨192,460⟩]⟩, ⟨219, [⟨0,192⟩, ⟨192,458⟩]⟩,
    ⟨224, [⟨0,192⟩, ⟨192,455⟩]⟩, ⟨228, [⟨0,192⟩, ⟨192,452⟩]⟩,
    ⟨232, [⟨0,192⟩, ⟨192,450⟩]⟩, ⟨237, [⟨0,192⟩, ⟨192,447⟩]⟩,
    ⟨240, [⟨0,192⟩, ⟨192,444⟩]⟩, ⟨244, [⟨0,192⟩, ⟨192,441⟩]⟩,
    ⟨248, [⟨0,192⟩, ⟨192,438⟩]⟩, ⟨251, [⟨0,192⟩, ⟨192,435⟩]⟩,
    ⟨255, [⟨0,192⟩, ⟨192,432⟩]⟩, ⟨258, [⟨0,192⟩, ⟨192,428⟩]⟩,
    ⟨261, [⟨0,192⟩, ⟨192,425⟩]⟩, ⟨264, [⟨0,192⟩, ⟨192,422⟩]⟩,
    ⟨266, [⟨0,192⟩, ⟨192,418⟩]⟩, ⟨269, [⟨0,192⟩, ⟨192,415⟩]⟩,
    ⟨271, [⟨0,192⟩, ⟨192,411⟩]⟩,
    ⟨273, [⟨0,192⟩, ⟨192,408⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_032 : Segment quarter 39 32 64 19471 :=
  Segment.checked 32 64 19471 [
    ⟨275, [⟨0,192⟩, ⟨192,404⟩]⟩, ⟨277, [⟨0,192⟩, ⟨192,400⟩]⟩,
    ⟨279, [⟨0,192⟩, ⟨192,397⟩]⟩, ⟨280, [⟨0,192⟩, ⟨192,393⟩]⟩,
    ⟨281, [⟨0,192⟩, ⟨192,389⟩]⟩, ⟨282, [⟨0,192⟩, ⟨192,385⟩]⟩,
    ⟨283, [⟨0,288⟩, ⟨288,381⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,377⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,373⟩]⟩, ⟨285, [⟨0,288⟩, ⟨288,369⟩]⟩,
    ⟨285, [⟨0,288⟩, ⟨288,364⟩]⟩, ⟨284, [⟨0,288⟩, ⟨288,360⟩]⟩,
    ⟨284, [⟨0,288⟩, ⟨288,356⟩]⟩, ⟨283, [⟨0,288⟩, ⟨288,351⟩]⟩,
    ⟨282, [⟨0,288⟩, ⟨288,347⟩]⟩, ⟨281, [⟨0,288⟩, ⟨288,342⟩]⟩,
    ⟨279, [⟨0,288⟩, ⟨288,338⟩]⟩, ⟨278, [⟨0,312⟩, ⟨312,333⟩]⟩,
    ⟨276, [⟨0,312⟩, ⟨312,328⟩]⟩, ⟨274, [⟨0,312⟩, ⟨312,324⟩]⟩,
    ⟨272, [⟨0,319⟩]⟩, ⟨270, [⟨0,314⟩]⟩,
    ⟨267, [⟨0,309⟩]⟩, ⟨264, [⟨0,304⟩]⟩,
    ⟨261, [⟨0,299⟩]⟩, ⟨258, [⟨0,293⟩]⟩,
    ⟨255, [⟨0,288⟩]⟩, ⟨251, [⟨0,283⟩]⟩,
    ⟨247, [⟨0,277⟩]⟩, ⟨243, [⟨0,271⟩]⟩,
    ⟨239, [⟨0,266⟩]⟩,
    ⟨234, [⟨0,260⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_064 : Segment quarter 39 64 96 7683 :=
  Segment.checked 64 96 7683 [
    ⟨230, [⟨0,254⟩]⟩, ⟨225, [⟨0,248⟩]⟩,
    ⟨219, [⟨0,242⟩]⟩, ⟨214, [⟨0,235⟩]⟩,
    ⟨208, [⟨0,229⟩]⟩, ⟨202, [⟨0,222⟩]⟩,
    ⟨196, [⟨0,215⟩]⟩, ⟨190, [⟨0,208⟩]⟩,
    ⟨183, [⟨0,201⟩]⟩, ⟨176, [⟨0,193⟩]⟩,
    ⟨168, [⟨0,185⟩]⟩, ⟨161, [⟨0,177⟩]⟩,
    ⟨153, [⟨0,168⟩]⟩, ⟨144, [⟨0,159⟩]⟩,
    ⟨135, [⟨0,149⟩]⟩, ⟨125, [⟨0,139⟩]⟩,
    ⟨114, [⟨0,128⟩]⟩, ⟨103, [⟨0,115⟩]⟩,
    ⟨90, [⟨0,101⟩]⟩, ⟨75, [⟨0,84⟩]⟩,
    ⟨57, [⟨0,64⟩]⟩, ⟨30, [⟨0,32⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, [⟨229,275⟩]⟩, ⟨0, [⟨217,285⟩]⟩,
    ⟨0, [⟨207,293⟩]⟩, ⟨0, [⟨199,299⟩]⟩,
    ⟨0, [⟨191,304⟩]⟩,
    ⟨0, [⟨184,308⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_096 : Segment quarter 39 96 128 7705 :=
  Segment.checked 96 128 7705 [
    ⟨0, [⟨178,313⟩]⟩, ⟨0, [⟨171,316⟩]⟩,
    ⟨0, [⟨165,320⟩]⟩, ⟨0, [⟨159,323⟩]⟩,
    ⟨0, [⟨154,326⟩]⟩, ⟨0, [⟨148,329⟩]⟩,
    ⟨0, [⟨143,331⟩]⟩, ⟨0, [⟨138,333⟩]⟩,
    ⟨0, [⟨132,336⟩]⟩, ⟨0, [⟨127,338⟩]⟩,
    ⟨0, [⟨123,339⟩]⟩, ⟨0, [⟨118,341⟩]⟩,
    ⟨0, [⟨113,343⟩]⟩, ⟨0, [⟨108,344⟩]⟩,
    ⟨0, [⟨104,345⟩]⟩, ⟨0, [⟨99,347⟩]⟩,
    ⟨0, [⟨95,348⟩]⟩, ⟨0, [⟨91,348⟩]⟩,
    ⟨0, [⟨86,349⟩]⟩, ⟨0, [⟨82,350⟩]⟩,
    ⟨0, [⟨78,351⟩]⟩, ⟨0, [⟨74,351⟩]⟩,
    ⟨0, [⟨70,351⟩]⟩, ⟨0, [⟨66,352⟩]⟩,
    ⟨0, [⟨63,352⟩]⟩, ⟨0, [⟨59,352⟩]⟩,
    ⟨0, [⟨55,351⟩]⟩, ⟨0, [⟨52,351⟩]⟩,
    ⟨0, [⟨48,351⟩]⟩, ⟨0, [⟨45,350⟩]⟩,
    ⟨0, [⟨42,350⟩]⟩,
    ⟨0, [⟨39,349⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_128 : Segment quarter 39 128 160 11266 :=
  Segment.checked 128 160 11266 [
    ⟨0, [⟨35,348⟩]⟩, ⟨0, [⟨32,347⟩]⟩,
    ⟨0, [⟨30,346⟩]⟩, ⟨0, [⟨27,345⟩]⟩,
    ⟨0, [⟨24,344⟩]⟩, ⟨0, [⟨22,343⟩]⟩,
    ⟨0, [⟨19,341⟩]⟩, ⟨0, [⟨17,340⟩]⟩,
    ⟨0, [⟨15,338⟩]⟩, ⟨0, [⟨13,337⟩]⟩,
    ⟨0, [⟨12,335⟩]⟩, ⟨0, [⟨10,333⟩]⟩,
    ⟨0, [⟨9,331⟩]⟩, ⟨0, [⟨9,329⟩]⟩,
    ⟨0, [⟨8,326⟩]⟩, ⟨0, [⟨8,324⟩]⟩,
    ⟨0, [⟨8,322⟩]⟩, ⟨22, [⟨8,319⟩]⟩,
    ⟨45, [⟨8,316⟩]⟩, ⟨59, [⟨8,314⟩]⟩,
    ⟨71, [⟨7,311⟩]⟩, ⟨80, [⟨7,308⟩]⟩,
    ⟨89, [⟨5,305⟩]⟩, ⟨96, [⟨0,301⟩]⟩,
    ⟨103, [⟨0,298⟩]⟩, ⟨109, [⟨0,295⟩]⟩,
    ⟨114, [⟨0,291⟩]⟩, ⟨119, [⟨0,287⟩]⟩,
    ⟨123, [⟨0,284⟩]⟩, ⟨127, [⟨0,280⟩]⟩,
    ⟨131, [⟨0,276⟩]⟩,
    ⟨134, [⟨0,271⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_160 : Segment quarter 39 160 192 8573 :=
  Segment.checked 160 192 8573 [
    ⟨137, [⟨0,267⟩]⟩, ⟨140, [⟨0,263⟩]⟩,
    ⟨142, [⟨0,258⟩]⟩, ⟨144, [⟨0,253⟩]⟩,
    ⟨145, [⟨0,249⟩]⟩, ⟨146, [⟨0,244⟩]⟩,
    ⟨147, [⟨0,238⟩]⟩, ⟨148, [⟨0,233⟩]⟩,
    ⟨148, [⟨0,228⟩]⟩, ⟨147, [⟨0,222⟩]⟩,
    ⟨146, [⟨0,216⟩]⟩, ⟨145, [⟨0,210⟩]⟩,
    ⟨143, [⟨0,204⟩]⟩, ⟨141, [⟨0,197⟩]⟩,
    ⟨139, [⟨0,190⟩]⟩, ⟨136, [⟨0,183⟩]⟩,
    ⟨132, [⟨0,176⟩]⟩, ⟨128, [⟨0,168⟩]⟩,
    ⟨124, [⟨0,160⟩]⟩, ⟨119, [⟨0,152⟩]⟩,
    ⟨114, [⟨0,143⟩]⟩, ⟨107, [⟨0,133⟩]⟩,
    ⟨100, [⟨0,123⟩]⟩, ⟨92, [⟨0,111⟩]⟩,
    ⟨83, [⟨0,99⟩]⟩, ⟨72, [⟨0,84⟩]⟩,
    ⟨58, [⟨0,66⟩]⟩, ⟨38, [⟨0,42⟩]⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_192 : Segment quarter 39 192 224 0 :=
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
theorem segment039_224 : Segment quarter 39 224 256 0 :=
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
theorem segment039_256 : Segment quarter 39 256 288 0 :=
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
theorem segment039_288 : Segment quarter 39 288 320 4894 :=
  Segment.checked 288 320 4894 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨20, []⟩, ⟨38, [⟨0,36⟩]⟩,
    ⟨49, [⟨0,55⟩]⟩, ⟨57, [⟨0,68⟩]⟩,
    ⟨63, [⟨0,79⟩]⟩, ⟨68, [⟨0,88⟩]⟩,
    ⟨72, [⟨0,97⟩]⟩, ⟨76, [⟨0,104⟩]⟩,
    ⟨78, [⟨0,111⟩]⟩, ⟨80, [⟨0,118⟩]⟩,
    ⟨80, [⟨0,124⟩]⟩, ⟨80, [⟨0,130⟩]⟩,
    ⟨79, [⟨0,136⟩]⟩, ⟨77, [⟨0,141⟩]⟩,
    ⟨75, [⟨3,146⟩]⟩, ⟨72, [⟨8,150⟩]⟩,
    ⟨68, [⟨10,155⟩]⟩, ⟨63, [⟨11,159⟩]⟩,
    ⟨57, [⟨11,163⟩]⟩, ⟨50, [⟨12,167⟩]⟩,
    ⟨40, [⟨12,171⟩]⟩, ⟨25, [⟨12,174⟩]⟩,
    ⟨0, [⟨12,177⟩]⟩, ⟨0, [⟨11,180⟩]⟩,
    ⟨0, [⟨11,183⟩]⟩, ⟨0, [⟨12,186⟩]⟩,
    ⟨0, [⟨12,188⟩]⟩,
    ⟨0, [⟨13,191⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_320 : Segment quarter 39 320 352 3249 :=
  Segment.checked 320 352 3249 [
    ⟨0, [⟨15,193⟩]⟩, ⟨0, [⟨17,195⟩]⟩,
    ⟨0, [⟨19,197⟩]⟩, ⟨0, [⟨21,198⟩]⟩,
    ⟨0, [⟨24,200⟩]⟩, ⟨0, [⟨27,201⟩]⟩,
    ⟨0, [⟨30,202⟩]⟩, ⟨0, [⟨34,203⟩]⟩,
    ⟨0, [⟨37,204⟩]⟩, ⟨0, [⟨41,204⟩]⟩,
    ⟨0, [⟨45,205⟩]⟩, ⟨0, [⟨50,205⟩]⟩,
    ⟨0, [⟨54,204⟩]⟩, ⟨0, [⟨59,204⟩]⟩,
    ⟨0, [⟨64,203⟩]⟩, ⟨0, [⟨70,201⟩]⟩,
    ⟨0, [⟨76,200⟩]⟩, ⟨0, [⟨82,198⟩]⟩,
    ⟨0, [⟨89,195⟩]⟩, ⟨0, [⟨96,192⟩]⟩,
    ⟨0, [⟨105,187⟩]⟩, ⟨0, [⟨115,182⟩]⟩,
    ⟨0, [⟨127,173⟩]⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩,
    ⟨0, []⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_352 : Segment quarter 39 352 384 0 :=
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
theorem segment039_384 : Segment quarter 39 384 416 7267 :=
  Segment.checked 384 416 7267 [
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨0, []⟩,
    ⟨0, []⟩, ⟨51, [⟨0,58⟩]⟩,
    ⟨72, [⟨0,83⟩]⟩, ⟨89, [⟨0,102⟩]⟩,
    ⟨103, [⟨0,118⟩]⟩, ⟨115, [⟨0,132⟩]⟩,
    ⟨126, [⟨0,145⟩]⟩, ⟨136, [⟨0,156⟩]⟩,
    ⟨145, [⟨0,167⟩]⟩, ⟨154, [⟨0,177⟩]⟩,
    ⟨162, [⟨0,187⟩]⟩, ⟨169, [⟨0,196⟩]⟩,
    ⟨176, [⟨0,205⟩]⟩, ⟨183, [⟨0,214⟩]⟩,
    ⟨189, [⟨0,222⟩]⟩, ⟨195, [⟨0,230⟩]⟩,
    ⟨201, [⟨0,237⟩]⟩, ⟨206, [⟨0,245⟩]⟩,
    ⟨211, [⟨0,252⟩]⟩, ⟨216, [⟨0,259⟩]⟩,
    ⟨220, [⟨0,266⟩]⟩,
    ⟨225, [⟨0,272⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_416 : Segment quarter 39 416 448 19457 :=
  Segment.checked 416 448 19457 [
    ⟨228, [⟨0,279⟩]⟩, ⟨232, [⟨0,285⟩]⟩,
    ⟨235, [⟨0,291⟩]⟩, ⟨239, [⟨0,297⟩]⟩,
    ⟨242, [⟨0,303⟩]⟩, ⟨244, [⟨0,309⟩]⟩,
    ⟨247, [⟨0,314⟩]⟩, ⟨249, [⟨0,320⟩]⟩,
    ⟨251, [⟨0,325⟩]⟩, ⟨253, [⟨0,331⟩]⟩,
    ⟨254, [⟨0,336⟩]⟩, ⟨255, [⟨0,341⟩]⟩,
    ⟨257, [⟨0,346⟩]⟩, ⟨257, [⟨0,351⟩]⟩,
    ⟨258, [⟨0,356⟩]⟩, ⟨258, [⟨0,361⟩]⟩,
    ⟨258, [⟨0,366⟩]⟩, ⟨258, [⟨0,370⟩]⟩,
    ⟨258, [⟨0,375⟩]⟩, ⟨257, [⟨0,379⟩]⟩,
    ⟨256, [⟨0,384⟩]⟩, ⟨255, [⟨0,388⟩]⟩,
    ⟨254, [⟨0,392⟩]⟩, ⟨252, [⟨0,396⟩]⟩,
    ⟨251, [⟨0,400⟩]⟩, ⟨249, [⟨0,404⟩]⟩,
    ⟨247, [⟨0,408⟩]⟩, ⟨245, [⟨0,412⟩]⟩,
    ⟨242, [⟨0,416⟩]⟩, ⟨240, [⟨0,420⟩]⟩,
    ⟨237, [⟨0,423⟩]⟩,
    ⟨234, [⟨0,427⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_448 : Segment quarter 39 448 480 20074 :=
  Segment.checked 448 480 20074 [
    ⟨231, [⟨0,430⟩]⟩, ⟨228, [⟨0,434⟩]⟩,
    ⟨225, [⟨0,437⟩]⟩, ⟨221, [⟨0,440⟩]⟩,
    ⟨217, [⟨0,443⟩]⟩, ⟨213, [⟨0,446⟩]⟩,
    ⟨209, [⟨0,449⟩]⟩, ⟨205, [⟨0,452⟩]⟩,
    ⟨201, [⟨0,455⟩]⟩, ⟨196, [⟨0,458⟩]⟩,
    ⟨192, [⟨0,461⟩]⟩, ⟨187, [⟨0,463⟩]⟩,
    ⟨182, [⟨0,466⟩]⟩, ⟨177, [⟨0,468⟩]⟩,
    ⟨171, [⟨0,471⟩]⟩, ⟨166, [⟨0,473⟩]⟩,
    ⟨161, [⟨0,475⟩]⟩, ⟨155, [⟨0,477⟩]⟩,
    ⟨149, [⟨0,479⟩]⟩, ⟨143, [⟨0,481⟩]⟩,
    ⟨137, [⟨0,483⟩]⟩, ⟨131, [⟨0,485⟩]⟩,
    ⟨125, [⟨0,487⟩]⟩, ⟨119, [⟨0,489⟩]⟩,
    ⟨112, [⟨0,490⟩]⟩, ⟨106, [⟨0,492⟩]⟩,
    ⟨99, [⟨0,493⟩]⟩, ⟨92, [⟨0,495⟩]⟩,
    ⟨85, [⟨0,496⟩]⟩, ⟨78, [⟨5,497⟩]⟩,
    ⟨70, [⟨13,498⟩]⟩,
    ⟨63, [⟨17,500⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem segment039_480 : Segment quarter 39 480 512 16479 :=
  Segment.checked 480 512 16479 [
    ⟨55, [⟨19,501⟩]⟩, ⟨46, [⟨20,501⟩]⟩,
    ⟨37, [⟨21,502⟩]⟩, ⟨27, [⟨21,503⟩]⟩,
    ⟨11, [⟨22,504⟩]⟩, ⟨0, [⟨23,504⟩]⟩,
    ⟨0, [⟨24,505⟩]⟩, ⟨0, [⟨25,505⟩]⟩,
    ⟨0, [⟨27,506⟩]⟩, ⟨0, [⟨29,506⟩]⟩,
    ⟨0, [⟨31,506⟩]⟩, ⟨0, [⟨34,506⟩]⟩,
    ⟨0, [⟨37,506⟩]⟩, ⟨0, [⟨41,506⟩]⟩,
    ⟨0, [⟨45,506⟩]⟩, ⟨0, [⟨49,506⟩]⟩,
    ⟨0, [⟨54,505⟩]⟩, ⟨16, [⟨58,505⟩]⟩,
    ⟨30, [⟨63,504⟩]⟩, ⟨40, [⟨67,504⟩]⟩,
    ⟨49, [⟨0,17⟩, ⟨71,503⟩]⟩, ⟨57, [⟨0,29⟩, ⟨74,502⟩]⟩,
    ⟨65, [⟨0,37⟩, ⟨77,502⟩]⟩, ⟨73, [⟨0,45⟩, ⟨80,501⟩]⟩,
    ⟨80, [⟨0,53⟩, ⟨81,500⟩]⟩, ⟨88, [⟨0,62⟩, ⟨81,499⟩]⟩,
    ⟨95, [⟨0,75⟩, ⟨76,96⟩, ⟨96,498⟩]⟩, ⟨102, [⟨0,72⟩, ⟨72,96⟩, ⟨96,496⟩]⟩,
    ⟨109, [⟨0,72⟩, ⟨72,96⟩, ⟨96,495⟩]⟩, ⟨116, [⟨0,96⟩, ⟨96,494⟩]⟩,
    ⟨122, [⟨0,96⟩, ⟨96,192⟩, ⟨192,492⟩]⟩,
    ⟨129, [⟨0,96⟩, ⟨96,192⟩, ⟨192,491⟩]⟩
  ] (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row039 : Segment quarter 39 0 512 147528 :=
  (Segment.join (Segment.join (Segment.join (Segment.join segment039_000 segment039_032) (Segment.join segment039_064 segment039_096)) (Segment.join (Segment.join segment039_128 segment039_160) (Segment.join segment039_192 segment039_224))) (Segment.join (Segment.join (Segment.join segment039_256 segment039_288) (Segment.join segment039_320 segment039_352)) (Segment.join (Segment.join segment039_384 segment039_416) (Segment.join segment039_448 segment039_480))))

end EHP.Certificates.QuinticPaired

open Set MeasureTheory EHP EHP.Certificates.QuinticPaired EHP.Certificates.QuinticSineGrid
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro α hl hu
  obtain ⟨i,hi,hlo,hhi⟩ := EHP.exists_closed_strip_cell 8 (by decide) (Real.pi/256) (α-(32:ℝ)*(Real.pi/256)) (by linarith) (by linarith)
  let k := i+32
  have hk0 : 32 ≤ k := by dsimp [k]; omega
  have hk1 : k < 40 := by dsimp [k]; omega
  have hag : α ∈ alphaRange k := by
    change angle (2*k) ≤ α ∧ α ≤ angle (2*(k+1))
    unfold angle
    dsimp [k]
    push_cast at hlo hhi ⊢
    constructor <;> linarith
  have hrow : ∃ u, Segment quarter k 0 512 u ∧ 147058 ≤ u := by
    interval_cases k
    · exact ⟨_,row032,by decide⟩
    · exact ⟨_,row033,by decide⟩
    · exact ⟨_,row034,by decide⟩
    · exact ⟨_,row035,by decide⟩
    · exact ⟨_,row036,by decide⟩
    · exact ⟨_,row037,by decide⟩
    · exact ⟨_,row038,by decide⟩
    · exact ⟨_,row039,by decide⟩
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

