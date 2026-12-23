import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
# Paired positive areas on a phase interval

For every phase cell I computed the four cubic polynomials for each
angular column. I located positive runs in squared height and subdivided
each run until all four Bernstein tests passed. I also computed the
largest integral slope endpoint that satisfies the strict vertex bounds.
All bands, slope endpoints, disjointness conditions and area totals are
then checked independently by the kernel.

The interpolation argument, integration lemmas, sine table, segment
verifier and final assembly follow @bigdegenenergy's proof for phase
cells 32 through 39 (Apache-2.0).
Source: https://github.com/lefttosolve2/open-math-agents/blob/be17ac732cf388083aeaefc56a42c2a9a072826a/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean
-/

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



/-- Low fields first. Each band stores its two endpoints in 10 bits apiece. -/
def readBands : ℕ → ℕ → List Band :=
  Nat.rec (motive := fun _ => ℕ → List Band) (fun _ => [])
    (fun _ more n =>
      ⟨Nat.land n 1023, Nat.land (Nat.shiftRight n 10) 1023⟩ :: more (Nat.shiftRight n 20))

/-- A column starts with its 9-bit slope endpoint and a 4-bit band count. -/
def readColumns : ℕ → ℕ → List Column :=
  Nat.rec (motive := fun _ => ℕ → List Column) (fun _ => [])
    (fun _ more n =>
      let count := Nat.land (Nat.shiftRight n 9) 15
      let tail := Nat.shiftRight n 13
      ⟨Nat.land n 511, readBands count tail⟩ :: more (Nat.shiftRight tail (Nat.mul count 20)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_000 : Segment quarter 0 0 32 18725 :=
  Segment.checked 0 32 18725 (readColumns 32 0x75ceb3ac00261bb4769da3b0ec001af9dc3b8ee1dc77000d72ef1de778ee3b8006b4780f03c0781e000357bc6789e23c0f0001aa5e53c8f21e479000d46f39e6798f23c80069e7a0f43d07a1e80034c3d47a9ea3d0f4001a49ec3d8f61ec7b000d18f71ee7b8f63d8006867bcf73dc7b1ec003403e27c1f03e0f80019e5f23e4f91f07c000ce6fa1f47d0fa3e80066d7d4fa3e87d1f43e0f8004333ec7d9f63e8fa1f07c002181f73ecfb1f47d0f83e0010b2fc1f87e0fc3f07e1f8008527e4fc3f07e1f83f0fc004263f47e9fa3f0fc1f87e0f83e002915fb0ac47cfe05c2377f42f1183fa1788a5fe0bc444ff05e21b7fc2e10a3fe168831ff0b4406ff858200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_032 : Segment quarter 0 32 64 21388 :=
  Segment.checked 32 64 21388 (readColumns 32 0x59400188ad45a96a0014456e2dcb7000a24b99725c8005125dcbb2ec00288af85f17c00144580300c0000a20c218461000510620c431000287b186318c00143990320c8000a18ca1946500050b660cc33000284b386719c00141da0340d0000a0ad19a26880050369cd334c002803566a9aa0013f9ae35cd70009f6d89b06c0004f86d4da3680027ab706e1b80013c9bb374dd0009dcdf1be6f8004ea704e038000273b88711c400138dc738ce30009bee51ca728004db734e63980026b3a0741d0001349d23a4e900099aea9d4750004c8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_064 : Segment quarter 0 64 96 15379 :=
  Segment.checked 64 96 15379 (readColumns 32 0x2340013e130000a1ca3000520568002992d80015097e000aa4c8000560680002b73600015f1c0000b10e7000594770002d03d40016b1f8000b6d020005c0848002e443c00174a2a000bb51b0005e2908002f449c0017c25a000bed320005fc9c0003014f400182286000c1948000610a680030a548001862ae000c355c00061eb0800310)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_096 : Segment quarter 0 96 128 902 :=
  Segment.checked 96 128 902 (readColumns 32 0x1c000232144001238c600095c730004ca40800271)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_128 : Segment quarter 0 128 160 5846 :=
  Segment.checked 128 160 5846 (readColumns 32 0x4541810022e0d0801180744008c840200468231002361388011c0a84008e05c2004743110023a1a88011d0e44008e87a200474411002382308011c1284008d89e200468531002322c0801181744008b0c620045468100226370801101d0400870f420042c8010020e438801032384007f92c2003e49f1001e4550800e92dc400000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_160 : Segment quarter 0 160 192 9129 :=
  Segment.checked 160 192 9129 (readColumns 32 0x288001381500009c8ae0004e65a0002732e80013997e0009ccc40004e264800270338001371a60009acd70004d06d80026537c001309c6000970e70104ae7580c2513bc081251e4040904f502446e7c01222a3ec0910a1fc04880101024400820122004180a1002100508010b02c4008681a20043c0e1002220808011204c4008a02a200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_192 : Segment quarter 0 192 224 2207 :=
  Segment.checked 192 224 2207 (readColumns 32 0x4c0010c0640008b4440004762980024517c001270d4000954730004b63e0002602140013291a0009a0940004d84d80026e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_224 : Segment quarter 0 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_256 : Segment quarter 0 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_288 : Segment quarter 0 288 320 2298 :=
  Segment.checked 288 320 2298 (readColumns 32 0x2740013792c0009b08f0004d2438002661fc001310ee0009746d0004ae3180025015c001248940008fc3a0004661180022200000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_320 : Segment quarter 0 320 352 9043 :=
  Segment.checked 320 352 9043 (readColumns 32 0x44c171002240a080110048400870202004300e1002140608010802c4008301420041009100202048800fe0244007e0122003e40910e9ec0488b8f2024474778102443ac071261d0030948e40004b07000025d370001311b0000998d40004d26780026c3280013718a0009c0c00004e25d8002722d8001399600009c8aa0004e452000270)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_352 : Segment quarter 0 352 384 5576 :=
  Segment.checked 352 384 5576 (readColumns 32 0xe72d4400789502003e09e1001fc4a8801022344008310c2004247f1002183c88010f1c8400888da20044c6710022a308801161704008b8ae200464521002322708011a1244008d88820046c401002361e08011b0e04008d86820046c301002341688011a0a44008c84c2004602210022e0f8801160704008a032200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_384 : Segment quarter 0 384 416 1036 :=
  Segment.checked 384 416 1036 (readColumns 32 0x2180013b0f20009a86a0004ba2c80024e10c0011d84400087c000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_416 : Segment quarter 0 416 448 15531 :=
  Segment.checked 416 448 15531 (readColumns 32 0x58c001882bc000c3d5900061caa00030c53c00185294000c254500060ea00003044e80018126a000bfd2f0005f8950002f94900017b23c000bc9180005dc890002ea4300017320a000b84ff0005ba7c0002d83c4001691d4000b34e300058e6d8002c134c0015d196000accc30005585d0002a42c40014e14e000a509d00051449000281)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_448 : Segment quarter 0 448 480 21398 :=
  Segment.checked 448 480 21398 (readColumns 32 0x758eb3ac002633a6749d2001329d13a0e800099ee71ce738004d472ce53940026c392721c8001371c638ce30009c2e19c2708004e5700e03800027437a6f1bc0013b1ba374dd0009e0db1b66d8004f36ccd93640027b3606c1b00013e5ac358d60009f8d49a86a0004ff694d234800280b44689a20014119e33ccf000a0ccd19a66800508658cb32c002853246499200142d8e31cc7000a1ac518a6280050e618c330c00287b04609820014417e2fcbf000a20bc9785e0005115d4ba2e800288ae25c1700014456c2d8b6000a22b3800311)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s000_480 : Segment quarter 0 480 512 18622 :=
  Segment.checked 480 512 18622 (readColumns 32 0x7fc2c1003fe160801ff0b4410ff85a2107f82e10bbfc170879fe0b844afe85c22c7f02e119bf81608e9fb09c0d000882fd1fa7e8fc3f07e1f83e0f800a487e4fc3f07e1f83f0fc00427bf07e1f83f0fc1f87e002155f73ecfb1f47d0f83e0010b8fb1f67d8fa3e87c1f0008637d0fa3e87d1f43e0f800434be67c9f23e0f80019c1f23e4f91f07c000cecf81f07c0f83e00067c7bcf73dc7b1ec00341bda7b1ec3d8f6001a25eb3d4f51e87a000d1ef49e87a0f43d0006957a0f43d07a1e80034dbcc799e63c8f2001a81e43c8f21e479000d4cf09e0780f03c0006ac77cef3bc771dc00358bba771dc3b8ee001ad9db3b4ed1d876000d78ec1d8760004c1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row000 : Segment quarter 0 0 512 147080 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s000_000 s000_032) (Segment.join s000_064 s000_096)) (Segment.join (Segment.join s000_128 s000_160) (Segment.join s000_192 s000_224))) (Segment.join (Segment.join (Segment.join s000_256 s000_288) (Segment.join s000_320 s000_352)) (Segment.join (Segment.join s000_384 s000_416) (Segment.join s000_448 s000_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_000 : Segment quarter 1 0 32 18830 :=
  Segment.checked 0 32 18830 (readColumns 32 0x758eb3ac002633b0761d8001305db3b4ed1d876000d78ee9dc770ee3b8006b777cef3bc771dc003593c2781e03c0f0001ab1e43c8f21e479000d4ef31e6798f23c8006a17a0f43d07a1e80034dbd27a1e83d0f4001a55eb3d4f51e87a000d1ef69ec7b0f63d8006897bcf73dc7b1ec00341be07c1f03e0f80019f5f23e4f91f07c000ceef99f27c8f83e0006707d0fa3e87d1f43e0f8004353ec7d9f63e8fa1f07c00218df73ecfb1f47d0f83e0010bafc1f87e0fc3f07e1f8008567e4fc3f07e1f83f0fc00427bf47e9fa3f0fc1f87e0f83e002921fb0a412000884fe05c23b7f02f11a3fa1808b5fe0c044cff06021f7f82f10c3fe170841ff0b4410ff85a200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_032 : Segment quarter 1 32 64 21380 :=
  Segment.checked 32 64 21380 (readColumns 32 0x58c001882d0000c456c2d8b6000a24b89705c0005125d4ba2e8002892f45e97a0014497e2fcbf000a22c118260800510618c330c002883166298a0014398f31cc7000a1ac99926480050c658cb32c002853346699a0014219e33ccf000a0cd11a268800504694d2348002813526a1a80013fdac358d60009fad81b06c0004fa6ccd93640027bb6c6d9b60013cdba374dd0009e0de9bc6f0004ed700e038000274b86709c2001395c638ce30009c2e49c8720004dd730e63980026cb9c739ce001351d13a0e80009a0e99d2748004cb)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_064 : Segment quarter 1 64 96 15223 :=
  Segment.checked 64 96 15223 (readColumns 32 0x2200013c128000a0c9f000518548002952cc0014f178000a98c400055a668002b53540015d9b8000b08e4000590758002ce3c8001699f2000b65000005bc830002e243000173a26000bad190005de8f8002f34940017ba54000be9300005fa9a8003004ec00181a80000c154500060ea580030954000185aaa000c355900061caf00030f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_096 : Segment quarter 1 96 128 825 :=
  Segment.checked 96 128 825 (readColumns 32 0x150002261200011f8b80009446d0004c03d80026d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_128 : Segment quarter 1 128 160 6120 :=
  Segment.checked 128 160 6120 (readColumns 32 0x458161002300c08011906c4008d03c20046c211002381208011d0a04008f0562004782f10023e1908011f0d84008f87420047c3e10023e2188011e11c4008f096200474501002382a88011b1684008c8be2004606410022c348801141bc400890ea20043c7b1002184108010922040082920200400981001f6508800f42ac40075170200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_160 : Segment quarter 1 160 192 9201 :=
  Segment.checked 160 192 9201 (readColumns 32 0x2800013814c0009c8ac0004e6590002742e00013a17a0009d0c30004e664000272334001381a20009b8d60004d66d00026837c001321c6000980e70004b67500a2553b8071279e404091cf502447c7c0122333ec091121fc0488010102440082012200418091002120508010b02c4008681820043c0d100222078801130444008a826200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_192 : Segment quarter 1 192 224 2093 :=
  Segment.checked 192 224 2093 (readColumns 32 0x520008983e00046c2700024216c001258cc00094c700004b23c80025f2080013191400099c920004d64c80026e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_224 : Segment quarter 1 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_256 : Segment quarter 1 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_288 : Segment quarter 1 288 320 2396 :=
  Segment.checked 288 320 2396 (readColumns 32 0x27c001379320009b4920004d445000267208001318f4000978710004b2338002531700012609e00090c410004701680022a00800000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_320 : Segment quarter 1 320 352 8953 :=
  Segment.checked 320 352 8953 (readColumns 32 0x448191002220b08010f04c400870222004300f100214068801080304008301620040c0a100202048800fe0244007e0122003e4091001ec048890f30244667781223e3b0081231d0038938e50144a87080025a3740012f9b200098cd50004cc6800026932c0013618e0009b8c20004e05e8002712dc001391640009c8ac0004e253000270)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_352 : Segment quarter 1 352 384 5308 :=
  Segment.checked 352 384 5308 (readColumns 32 0x731682003c0a71001ee4e8800fc25040080918200414851002103f08010b1dc400868e220043c6b100222330801131804008a8b62004585610022e288801181304008c090200464431002321f8801190ec4008c86e20046433100232178801180b04008b85020045c2510022c108801150784008a036200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_384 : Segment quarter 1 384 416 1126 :=
  Segment.checked 384 416 1126 (readColumns 32 0x22c0013d0fc0009bc700004c630000254130001218640008b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_416 : Segment quarter 1 416 448 15682 :=
  Segment.checked 416 448 15682 (readColumns 32 0x594001882c0000c3d5b00061cab00030c54800185a98000c254700060ea10003054f400181a6e000c01320005fa960002fa49c0017ba42000bd11b0005e08a8002ec43800174210000b8d020005be7d8002da3d00016a1da000b3ce60005926f8002c335c0015e99e000ad8c700055e5f0002a72d400150156000a5ca100051c4b000285)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_448 : Segment quarter 1 448 480 21401 :=
  Segment.checked 448 480 21401 (readColumns 32 0x75ceb3ac00261baa751d4001321d23a4e900099ae81d0740004d1734e63980026b394729ca001369c738ce30009bce21c4710004e2704e03800027337c6f9be0013a9bb374dd0009dcdc1b86e0004f16d4da3680027a3626c1b00013ddae35cd70009f4d51aa6a8004fd69cd334c00280346689a2001409a0340d0000a08ce19c67000506660cc330002843286519400142990320c8000a18c618c6300050d620c4310002873086118400143d80300c0000a20be17c5f0005105dcbb2ec00288ae65c9720014456e2dcb7000a22b5000310)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s001_480 : Segment quarter 1 480 512 18520 :=
  Segment.checked 480 512 18520 (readColumns 32 0x7fc2c1003fe160801ff0b0404ff85a20c7fc2d109bfc170869fe0b8442fe85c2297f42d1183f81608d9fb0a447afd1fa7e8fc3f07e1f83e0f800a447e4fc3f07e1f83f0fc00425bf07e1f83f0fc1f87e002149f73ecfb1f47d0f83e0010b0fb1f67d8fa3e87c1f00085f7d4fa3e87d1f43e0f8004333e87d1f43e8fa0019b1f23e4f91f07c000ce6f89f07c0f83e0006797bcf73dc7b1ec0033fbdc7b9ee3d8f6001a15ec3d8f61ec7b000d18f51ea7a8f43d0006927a0f43d07a1e80034bbce799e63c8f2001a75e53c8f21e479000d46f19e2788f03c0006a9780f03c0781e0003573bc779de3b8ee001acddc3b8ee1dc77000d72ed1da768004be)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row001 : Segment quarter 1 0 512 147058 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s001_000 s001_032) (Segment.join s001_064 s001_096)) (Segment.join (Segment.join s001_128 s001_160) (Segment.join s001_192 s001_224))) (Segment.join (Segment.join (Segment.join s001_256 s001_288) (Segment.join s001_320 s001_352)) (Segment.join (Segment.join s001_384 s001_416) (Segment.join s001_448 s001_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_000 : Segment quarter 2 0 32 18929 :=
  Segment.checked 0 32 18929 (readColumns 32 0x754ea3a800264bae759d6001311da3b4ed1d876000d7eee1dc770ee3b8006ba778ef3bc771dc0035a3c0781e03c0f0001abde33c4f11e078000d54f29e4790f23c8006a479cf33cc791e40034f3d07a1e83d0f4001a61ea3d4f51e87a000d26f61ec7b0f63d80068d7b8f73dc7b1ec003433de7b9ee3d8f6001a01f13e0f81f07c000cf4f91f27c8f83e0006747d0fa3e87d1f43e0f800436bea7d1f43e8fa1f07c00219df63ecfb1f47d0f83e0010c0fb9f67d8fa3e87c1f0008597e0fc3f07e1f83f0fc00429bf27e1f83f0fc1f87e002131fa3f4fd1f87e0fc3f0bc2f07c1f00188afd85a23e7f03011bbfa1888c1fd0c4452ff0602227f83010dbfe178851ff0b841aff85a204)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_032 : Segment quarter 2 32 64 21366 :=
  Segment.checked 32 64 21366 (readColumns 32 0x584001882cc000c456a2d4b5000a24b796e5b8005125ccb92e4002892f05e1780014497c2f8be000a24c018060000511610c2308002883126218800143d8d318c6000a1cc89906400050d654ca32800285b30661980014299c338ce000a10d01a068000506690d234800281b4e699a6001405ab354d50009fcd71ae6b8004fb6c8d93640027c36a6d1b40013d5b8370dc0009e4dd9ba6e8004ef6f8df37c00275b82701c000139dc4388e20009c6e39c6718004df728e53940026db9a731cc00135dd03a0e80009a4e91d2748004ce)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_064 : Segment quarter 2 64 96 15063 :=
  Segment.checked 64 96 15063 (readColumns 32 0x20c0013a11e0009f89a000510528002922bc0014d170000a8cc1000554648002b23440015c9b2000afce100058a740002cb3bc001689ec000b5cfd0005b8818002e142800172a20000ba9160005dc8e0002f24880017aa50000be52d0005f8998002ff4e00018127c000c114300060ea400030953400185aa4000c315700061cae00030f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_096 : Segment quarter 2 96 128 782 :=
  Segment.checked 96 128 782 (readColumns 32 0x3acb910000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b0002150f80011b8a8000928660004b43b000268)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_128 : Segment quarter 2 128 160 6346 :=
  Segment.checked 128 160 6346 (readColumns 32 0x45c141002300b88011a0644008d8382004701f10023a1108011e0944008f8522004802c100240180801210cc4009086e2004843b1002421f8801201104009009020047c4d10023c2888011d1584008e0b620046c60100232328801181ac4008b0e020044c761002223e08010e20c40085114200418911002044c8800fc2884007a958200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_160 : Segment quarter 2 160 192 9287 :=
  Segment.checked 160 192 9287 (readColumns 32 0x274001381480009c8aa0004e8588002752d80013a9780009d4c10004e863800273330001391a00009c0d50004da6c80026a378001339c400098ce60004bc750002593b4061299e2038930f50204887c01223b3ec091179fc0488750102440082012200418091002120488010b028400870162004400c100224070801140404008a824200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_192 : Segment quarter 2 192 224 2009 :=
  Segment.checked 192 224 2009 (readColumns 32 0x3a000878370004622400023e158001240c40009406c0004ae3b00025d1fc0013110e0009988f0004d44b00026d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_224 : Segment quarter 2 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_256 : Segment quarter 2 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_288 : Segment quarter 2 288 320 2506 :=
  Segment.checked 288 320 2506 (readColumns 32 0x284001379360009b4940004d446800267214001320fa000980740004b635800255180001270a80009184700047a1b0002300700010e80000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_320 : Segment quarter 2 320 352 8866 :=
  Segment.checked 320 352 8866 (readColumns 32 0x4441a1002200c08010f0544008682620042c11100212078801070344008281620040c0a100202050800fe0244007e0122003e4091001ec048850f3024452780122363b0091209d2040924e501c4a0710082563780012d9b4000980d50004c668800267334001351900009b0c30004dc5f00026f2e4001381660009c4ad0004e253800270)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_352 : Segment quarter 2 352 384 5043 :=
  Segment.checked 352 384 5043 (readColumns 32 0x394b31001dc530800f526c4007d9262003fc8b100206418801061f0400848ec2004307010021c35080110190400888be20044c5a1002282a8801151404008b09620045c4710022e210801170f84008c07420045c3610022e190801170b84008b0542004542710022a120801140804008983a200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_384 : Segment quarter 2 384 416 1254 :=
  Segment.checked 384 416 1254 (readColumns 32 0x2400013f9080009d0760004d03380025a1540012587c0008dc1600042a000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_416 : Segment quarter 2 416 448 15830 :=
  Segment.checked 416 448 15830 (readColumns 32 0x59c001882c4000c3d5e00061cac80030d55000185a9e000c294a000610a20003064fc00182274000c05340005fc978002fb4a40017c246000bd51d0005e28b8002ed44400174a16000b95050005c07f0002dc3dc0016b9e0000b44e9000598710002c63680015f9a4000ae4ca000564610002ab2e40015195e000a6ca50005244d800289)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_448 : Segment quarter 2 448 480 21409 :=
  Segment.checked 448 480 21409 (readColumns 32 0x760ec3b0002603ac759d6001315d33a4e9000994e89d0740004cf738e739c00269b96729ca001361c9390e40009b8e31c6718004e070ce138400272380701c00013a1bd378de0009d6dd1ba6e8004ef6d8db36c002793666c9b20013d9b0360d80009f2d61ac6b0004fb6a4d43500027f34a691a4001405a1340d0000a06cf19e67800505668cd33400283b2c6599600142592324c9000a16c718e6380050c628c531400286b0c6198600143982304c1000a1ebf17e5f8005105e4bc2f0002882ea5d174001445702e0b8000a22b6000310)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s002_480 : Segment quarter 2 480 512 18407 :=
  Segment.checked 480 512 18407 (readColumns 32 0x7fc2d1003fe160801ff0b0400ff8582077fc2c107bfc168859fe0b443cff05a2257f42d1163f81608cdfc0a8474fd8482417e8fd3f47e1f83f0fc1f07c00523bf27e1f83f0fc1f87e002139f83f0fc1f87e0fc3f0010aafb9f67d8fa3e87c1f00085c7d8fb3ec7d1f43e0f8004313e87d1f43e8fa0019a5f33e4f91f07c000cdef91f27c8f83e0006767c0f83e07c1f00033e3dc7b9ee3d8f6001a09ed3d8f61ec7b000d10f59ea7a8f43d00068e7a4f43d07a1e80034a3ce799e63c8f2001a69e63ccf31e479000d40f21e4790f23c8006a6784f03c0781e000355bbe779de3b8ee001ac5dd3b8ee1dc77000d6ced9da768004bb)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row002 : Segment quarter 2 0 512 147097 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s002_000 s002_032) (Segment.join s002_064 s002_096)) (Segment.join (Segment.join s002_128 s002_160) (Segment.join s002_192 s002_224))) (Segment.join (Segment.join (Segment.join s002_256 s002_288) (Segment.join s002_320 s002_352)) (Segment.join (Segment.join s002_384 s002_416) (Segment.join s002_448 s002_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_000 : Segment quarter 3 0 32 19037 :=
  Segment.checked 0 32 19037 (readColumns 32 0x74ce93a400265bac759d600131dd83b0ec1d876000d84ed9da768ec3b0006bd774ee3b8771dc0035bbbe779de3b8ee001ac9e13c0f01e078000d5af21e4790f23c8006a7798f33cc791e400350bce799e63c8f2001a71e93d0f41e87a000d2cf59ea7a8f43d0006907b4f63d87b1ec003453dc7b9ee3d8f6001a11f03e0f81f07c000cfaf91f27c8f83e0006777ccf93e47c1f000338be87d1f43e8fa1f07c0021a9f63ecfb1f47d0f83e0010c8fb9f67d8fa3e87c1f00085d7e0fc3f07e1f83f0fc0042b3f27e1f83f0fc1f87e002141fa3f4fd1f87e0fc3f07c1f001492fd8580b0004427f03011dbf81888d1fd0c445afe8622267f83110fbfc180861ff0bc422ff85c209)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_032 : Segment quarter 3 32 64 21356 :=
  Segment.checked 32 64 21356 (readColumns 32 0x57c001882c6000c45682d0b4000a24b696c5b0005125c4b82e000289aec5d97600144d7a2f4bd000a24bf17e5f800512608c130400288b0e619860014418b314c5000a1ec798e6380050e64cc93240028632e6599600142d9a334cd000a12cf19e67800507688d134400282b4a691a4001409a9350d4000a00d61ac6b0004fd6c0d83600027d3666c9b20013ddb736cdb0009e8dd1ba6e8004f16f4de37800276b80701c00013a5c3384e10009cce31c6718004e2724e43900026eb98731cc001365ce39ce70009aae89d0740004d0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_064 : Segment quarter 3 64 96 14900 :=
  Segment.checked 64 96 14900 (readColumns 32 0x1f8001379140009e8960005085080028e2ac0014b968000a7cbd00054e630002af3380015b1ac000af4dd000586728002c93b0001679e6000b50fa0005b4800002df41c00171a1a000ba1130005d88c8002f047c0017a24a000be12b0005f6980002fe4d800180a76000c0d4100060ca300030852c001852a0000c315500061cad00030f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_096 : Segment quarter 3 96 128 750 :=
  Segment.checked 96 128 750 (readColumns 32 0x3d8ad1001d85d08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c80011609800090c600004a838000262)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_128 : Segment quarter 3 128 160 6554 :=
  Segment.checked 128 160 6554 (readColumns 32 0x460121002320a88011b05c4008e0342004741d10023c1008011f08c4009004c2004842a100244168801220c44009106a20048c381002461e0801221044009108a20048849100242270801201484008f8ae2004785c10023a3088011b19c4008c8d820045c7210022a3c0801121f8400879082004308b100210490801032684007e946200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_160 : Segment quarter 3 160 192 9370 :=
  Segment.checked 160 192 9370 (readColumns 32 0x26c001381440009c8a80004e8578002752d40013b1740009d8c00004ec628002753280013999e0009c8d40004de6c00026d374001351c2000998e50004c47480025d3b40312c1e2030944f40204947b8102423ec0911b9fc0488a9010244288201220041c091002120488010c024400870142004400b100224068801140384008b020200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_192 : Segment quarter 3 192 224 1898 :=
  Segment.checked 192 224 1898 (readColumns 32 0x402e00045421000239144001220bc000934690004aa3980025b1f0001301080009948c0004d24a00026d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_224 : Segment quarter 3 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_256 : Segment quarter 3 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_288 : Segment quarter 3 288 320 2589 :=
  Segment.checked 288 320 2589 (readColumns 32 0x28c0013793a0009b4960004d64780026822000132900000984770004b837000257190001288b20009244c0004801e8002350a00011300000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_320 : Segment quarter 3 320 352 8771 :=
  Segment.checked 320 352 8771 (readColumns 32 0x4401d10021e0d08010e05c4008602820042c12100212080801070384008281820040c0b100200050800fe0244007e0122003e4091001ec048800f302443a7801222e3b40911d1d204890ce60204967100c2523780212b9b4000970d60004c269000264338001339920009a8c40004d85f80026e2e80013796a0009c0af0004e054800270)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_352 : Segment quarter 3 352 384 4782 :=
  Segment.checked 352 384 4782 (readColumns 32 0x1c6588800ed2904007a1342003e4911001fc44880102208400828f6200420751002143788010c1a4400870c62004405e1002222c08011214c4008989e2004504a10022a228801151044008b07a2004583910022a1a8801150c44008a85a200450291002261308011208c40088840200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_384 : Segment quarter 3 384 416 1364 :=
  Segment.checked 384 416 1364 (readColumns 32 0x250001419120009e07c0004da36800260174001288900008fc2b00044c000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_416 : Segment quarter 3 416 448 15974 :=
  Segment.checked 416 448 15974 (readColumns 32 0x5a4001882ca000c3d6000061cad80030d558001862a2000c294c000610a380030650800182278000c09370005fe988002fc4b00017ca4c000bd9200005e68d0002ef45000175a1c000b9d070005c4808002de3e80016c9e6000b4cec00059c728002c8374001611ac000aecce00056a628002ae2f000153166000a78aa00052c4f80028d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_448 : Segment quarter 3 448 480 21408 :=
  Segment.checked 448 480 21408 (readColumns 32 0x768ed3b40025ebae759d6001309d53a8ea00098ee91d2748004cc73ce739c00268b9a731cc001355ca394e50009b2e39c6718004de710e238800271382701c0001399be37cdf0009d2dd9ba6e8004ed6e0dc3700027836a6d1b40013d1b1360d80009eed71ae6b8004fa6a8d53540027e34e699a60013fda3344d1000a04d01a068000504670ce338002833306619800142194328ca000a12c81906400050b630c6318002863106218800143584308c2000a1cc01806000050f5ecbd2f4002882ee5d976001441722e4b9000a20b7000310)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s003_480 : Segment quarter 3 480 512 18318 :=
  Segment.checked 480 512 18318 (readColumns 32 0x7fc2d1003fe160801ff0b0400ff8582007fc2c105bfe160849fe0b0434ff0582217f42c1143fa1608bdfc0a846cfd84e23d7e8fd3f47e1f83f0fc1f07c005223f27e1f83f0fc1f87e002129f83f0fc1f87e0fc3f0010a2fb9f67d8fa3e87c1f0008587d8fb3ec7d1f43e0f80042fbea7d1f43e8fa001995f43e8fa1f47d000cd8f91f27c8f83e0006727c4f83e07c1f00033c3de7b9ee3d8f60019fdee3dcf71ec7b000d0af61ec7b0f63d80068b7a8f53d47a1e800348bd07a1e83d0f4001a5de73ccf31e479000d3af29e4790f23c8006a2788f13c4781e0003543c0781e03c0f0001ab9de3bcef1dc77000d66ee1dc770004b8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row003 : Segment quarter 3 0 512 147071 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s003_000 s003_032) (Segment.join s003_064 s003_096)) (Segment.join (Segment.join s003_128 s003_160) (Segment.join s003_192 s003_224))) (Segment.join (Segment.join (Segment.join s003_256 s003_288) (Segment.join s003_320 s003_352)) (Segment.join (Segment.join s003_384 s003_416) (Segment.join s003_448 s003_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_000 : Segment quarter 4 0 32 19145 :=
  Segment.checked 0 32 19145 (readColumns 32 0x748e93a4002673aa751d4001325d73aceb1d475000d88ed1da768ec3b0006bf770ee3b8771dc0035d3bc779de3b8ee001ad5e03c0f01e078000d60f19e2788f03c0006aa794f23c8791e4003523ce799e63c8f2001a7de83d0f41e87a000d32f51ea7a8f43d0006937b0f63d87b1ec00346bdc7b9ee3d8f6001a1def3dcf71ec7b000d02f89f07c0f83e00067a7c8f93e47c1f00033a3e87d1f43e8fa1f07c0021b9f53e8fa1f47d0f83e0010cefb1f67d8fa3e87c1f0008607dcfb3ec7d1f43e0f80042d3f07e1f83f0fc1f87e00214df93f0fc1f87e0fc3f001098fd1fa7e8fc3f07e1f85e1784e1383e0f800e467ec2f0280021fbf81908e1fd0c8462fe86422a7f832111bfc188871ff0c0428ff85e20d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_032 : Segment quarter 4 32 64 21338 :=
  Segment.checked 32 64 21338 (readColumns 32 0x570001882c2000c45662ccb3000a24b516a5a8005125bcb72dc00289ae65c97200144d782f0bc000a26be17c5f000512600c03000028930a6118400144589310c4000a20c698c6300050f644c832000286b2a6519400143199330cc000a14ce19c67000508680d034000283348691a4001411a734cd3000a02d59aa6a8004ff6b8d735c0027e3646c9b20013e5b5368da0009ecdc1b86e0004f36ecdd37400277b7c6f9be0013b1c1380e00009d0e21c4710004e471ce338c00270394729ca001371cd398e60009aee81d0740004d3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_064 : Segment quarter 4 64 96 14735 :=
  Segment.checked 64 96 14735 (readColumns 32 0x1e00013510a0009d8910005004e00028a29800149960000a70b9000548610002ac328001599a4000ae8da000580710002c73a4001669e0000b48f70005b07f0002dd41000171214000b99110005d68b8002ef47400179a46000bd9280005f4970002fd4cc00180272000c0d3e00060aa18003075240018529c000c2d5300061aac00030f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_096 : Segment quarter 4 96 128 769 :=
  Segment.checked 96 128 769 (readColumns 32 0x3fca41001f0578800ee2f04000000000000000000000000000000000000000000000000000000000000000000000000000000000000880010f8860008ec5800049c3480025d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_128 : Segment quarter 4 128 160 6743 :=
  Segment.checked 128 160 6743 (readColumns 32 0x460111002340988011c0584008e8302004781b10023e0f0801210844009084820048827100246158801240b8400920642004903610024a1d0801240f840092084200490461002462508012313c400910a82004845810023e2e88011e1884008e0d020046c6d100230398801161e4400898fe2004408510021a4608010925040082138200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_160 : Segment quarter 4 160 192 9432 :=
  Segment.checked 160 192 9432 (readColumns 32 0x264001379400009c8a60004e8568002752cc0013b1720009dcbe0004ee620002763240013a99c0009ccd30004e46b80026f370001361c00009a4e40004ca740002613b00012e1e0028958f401c49e7b8102483e80811f9fc0488cd010244488201220041c091002120488010c024400870142004400a100226060801150344008b01e200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_192 : Segment quarter 4 192 224 1810 :=
  Segment.checked 192 224 1810 (readColumns 32 0x240004461d800234130001200b2000928650004a4378002591e40012f9040009908a0004d04900026c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_224 : Segment quarter 4 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_256 : Segment quarter 4 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_288 : Segment quarter 4 288 320 2703 :=
  Segment.checked 288 320 2703 (readColumns 32 0x2940013713e0009b4980004d648800269228001331040009887a0004bc388002591a0001298ba000930510004882180023a0c40011682400085c0000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_320 : Segment quarter 4 320 352 8667 :=
  Segment.checked 320 352 8667 (readColumns 32 0x43c1f10021c0e08010d0644008582c200428141002100888010603c4008201c2004080c100200058800fe0284007d8122003e4091001ec048800f3024400780122233b4091191d40488f4e602048c7180e24d37c051299b6000964d70004ba6980026133c001329940009a0c50004d46080026c2ec0013716c0009bcb10004de5580026f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_352 : Segment quarter 4 352 384 4531 :=
  Segment.checked 352 384 4531 (readColumns 32 0xe22c0400761462003cc991001f0480800fc2204008010220040c7a10020c398801091b4400858ce2004346210021c2e08011015c400888a42004484d10022424880113110400898802004503c1002281b8801130d04008986020044c2c1002241408011109440088044200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_384 : Segment quarter 4 384 416 1460 :=
  Segment.checked 384 416 1460 (readColumns 32 0x2640014391c0009f4810004e4398002651900012c0a200091c38000464000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_416 : Segment quarter 4 416 448 16111 :=
  Segment.checked 416 448 16111 (readColumns 32 0x5ac001882ce000c3d6200061cae80030d560001862a6000c2d4e000612a480030751000182a7e000c0d390006009a0002fe4b80017da50000bdd230005e88e8002f045c00176220000ba10a0005c8820002df3f40016d9ec000b54ef0005a0740002ca384001621b2000af8d100056e648002b03000015496e000a84ae00053252000290)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_448 : Segment quarter 4 448 480 21413 :=
  Segment.checked 448 480 21413 (readColumns 32 0x76ced3b40025dbb0761d8001301d63aceb00098ae99d2748004c9744e83a00026739c739ce00134dcb394e50009aee49c8720004db718e338c0026fb86709c200138dc0380e00009cede9bc6f0004eb6e4dc3700027736c6d9b60013c9b3364d90009ead79ae6b8004f86b0d63580027db526a1a80013f9a5348d2000a00d09a068000502678cf33c00282b346699a00141d9632ccb000a10c91926480050a638c731c00285b146298a0014358630cc3000a1cc11826080050f5f4be2f800287af25e178001441742e8ba000a20b8000310)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s004_480 : Segment quarter 4 480 512 18206 :=
  Segment.checked 480 512 18206 (readColumns 32 0x7fc2e101bfe168801ff0b0400ff8562007fc2b102bfe158839fe0b042cff05821d7f42c1123fa1588adfc0a8464fe0502397ec221203f47e9fa3f0fc1f87e0f83e00291df93f0fc1f87e0fc3f00109cfc1f87e0fc3f07e1f8008547dcfb3ec7d1f43e0f80042dbec7d9f63e8fa001989f43e8fa1f47d000cd0f99f27c8f83e00066f7c8f93e47c1f00033abe07c1f03e0f80019edee3dcf71ec7b000d04f69ec7b0f63d8006887acf53d47a1e8003473d27a1e83d0f4001a51e73ccf31e479000d34f29e4790f23c80069f78cf13c4781e000352bc2781e03c0f0001aaddf3bcef1dc77000d60ee9dc770004b5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row004 : Segment quarter 4 0 512 147063 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s004_000 s004_032) (Segment.join s004_064 s004_096)) (Segment.join (Segment.join s004_128 s004_160) (Segment.join s004_192 s004_224))) (Segment.join (Segment.join (Segment.join s004_256 s004_288) (Segment.join s004_320 s004_352)) (Segment.join (Segment.join s004_384 s004_416) (Segment.join s004_448 s004_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_000 : Segment quarter 5 0 32 19231 :=
  Segment.checked 0 32 19231 (readColumns 32 0x744e83a000268ba6749d2001331d63aceb00098eec1d8760ec3b0006c276ced3b4761d80035ebba771dc3b8ee001ae1df3bcef1dc77000d64f09e0780f03c0006ad790f23c8791e400353bcc799e63c8f2001a89e73ccf31e479000d38f49e87a0f43d0006967acf53d47a1e8003483da7b1ec3d8f6001a29ee3dcf71ec7b000d08f81f07c0f83e00067e7c4f83e07c1f00033bbe67c9f23e0f81f07c0021c5f43e8fa1f47d0f83e0010d6fa9f47d0fa3e87c1f0008647dcfb3ec7d1f43e0f80042ebf07e1f83f0fc1f87e00215df93f0fc1f87e0fc3f0010a0fd1fa7e8fc3f07e1f83e0f800a497ec2e060002213f61908edfc0cc46afe86622e7f4331133fc19087dfe0c4430ff860211)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_032 : Segment quarter 5 32 64 21322 :=
  Segment.checked 32 64 21322 (readColumns 32 0x568001882be000c45642c8b2000a24b41685a0005135b4b62d800289ae25c17000144d762ecbb000a26bd17a5e8005135f8bf2fc00289306609820014498730cc3000a22c598a6280051063cc731c00287326649920014359732ccb000a16cd19a66800509678cf33c00283b44689a2001415a5348d2000a06d49a86a0005006b4d63580027f3606c1b00013edb3364d90009f0db9b66d8004f56e8dd37400278b7a6f1bc0013b9c0380e00009d4e19c2708004e6718e338c00271392721c8001379cc398e60009b4e71ce738004d5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_064 : Segment quarter 5 64 96 14563 :=
  Segment.checked 64 96 14563 (readColumns 32 0x1c8001329000009c48c0004f84c00028628800148158000a60b60005425f0002a931c0015819e000adcd700057c6f8002c4398001651da000b40f40005ac7d8002db40400170210000b910e0005d28a0002ed46800178a40000bd5260005f0958002fc4c40017fa6c000c093c000608a080030751800184a96000c2d5000061aaa80030e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_096 : Segment quarter 5 96 128 761 :=
  Segment.checked 96 128 761 (readColumns 32 0x4189d100200530800f92c04007797a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000700008c85000048e31800257)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_128 : Segment quarter 5 128 160 6925 :=
  Segment.checked 128 160 6925 (readColumns 32 0x464101002360908011c0504008f02c20047c191002400e08012207c4009184420049025100248140801250b04009305e2004983310024c1b8801260ec4009307e2004984310024c23880125130400920a020048c551002442d08012117c400900c8200478691002383788011a1d04008c0f4200454801002244388010e2384008512a200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_160 : Segment quarter 5 160 192 9511 :=
  Segment.checked 160 192 9511 (readColumns 32 0x2580013713c0009c4a40004e8558002752c40013b96e0009dcbd0004f0610002773200013b19a0009d4d20004e66b00027136c001379be0009b0e40004d0740002643b0001301de000968f30184a87b80e24d3e8081229fa0488ed0102445e8201221e418091002120488010c024400870122004440a100226058801150304008b81c200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_192 : Segment quarter 5 192 224 1719 :=
  Segment.checked 192 224 1719 (readColumns 32 0x150004301980022e1180011e0a800091c6100049e358002571d40012e8fc000988870004ce4780026b)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_224 : Segment quarter 5 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_256 : Segment quarter 5 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_288 : Segment quarter 5 288 320 2798 :=
  Segment.checked 288 320 2798 (readColumns 32 0x29c001371420009b49a0004d64a0002692340013310a00098c7d0004be3a80025b1ac0012a8c200093c5600048e2480023e0e4001190440008840000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_320 : Segment quarter 5 320 352 8581 :=
  Segment.checked 320 352 8581 (readColumns 32 0x4382110021a0f08010c06c400858302004241510020e098801060444008201e2004080d100200060800fe02c4007d8142003e4091001ec048800f3024400780122143b4091149d40488d8e702448071810248380071279b8020954d80004b46a00025e34000131196000994c70004d06100026a2f4001361700009b4b20004dc5680026e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_352 : Segment quarter 5 352 384 4284 :=
  Segment.checked 352 384 4284 (readColumns 32 0x7095e2003a8a21001e24b8800f723c4007d90e2003fc7f1002043c0801051c8400838d8200424661002163088010d16c400870ac20043c511002202608011111c400888862004483f1002241d0801120d8400890642004442f1002221588011009c40087848200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_384 : Segment quarter 5 384 416 1609 :=
  Segment.checked 384 416 1609 (readColumns 32 0x27800145924000a04860004ec3c80026b1a80012e8b2000938430004761100021f000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_416 : Segment quarter 5 416 448 16253 :=
  Segment.checked 416 448 16253 (readColumns 32 0x5b800187ad2000c3d6400061caf80030d56c001862ac000c2d51000612a600030851800183282000c113c0006029b0002fe4c40017e256000be5250005ea8f8002f246400177226000ba90d0005cc838002e14000016e1f2000b5cf20005a4758002cd390001639b8000b04d4000574660002b331000156176000a94b200053854000294)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_448 : Segment quarter 5 448 480 21409 :=
  Segment.checked 448 480 21409 (readColumns 32 0x770ee3b80025c3b2761d80012f5d73aceb000984ea9d4750004c7748e93a400265b9e739ce001341cd398e60009aae51ca728004d971ce338c0026eb88711c4001385c1380e00009cadf1be6f8004e96ecdd374002763706e1b80013c1b4368da0009e6d89b06c0004f66b8d735c0027cb546a9aa0013f1a734cd30009fcd19a26880050167ccf33c00281b386719c00141598330cc000a0eca19465000509640c8320002853186318c00143188310c4000a1ac21846100050e5fcbf2fc00287af65e97a00143d772ecbb000a1eb9000310)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s005_480 : Segment quarter 5 480 512 18121 :=
  Segment.checked 480 512 18121 (readColumns 32 0x7fc2e1043fe168801ff0b0400ff8562007fc2b1003fe158825ff0ac422ff0562197f82b1103fa15889dfd0a845cfe0502357ec2511e3f47e9fa3f0fc1f87e0f83e0781e00310df93f0fc1f87e0fc3f001094fc1f87e0fc3f07e1f8008517dcfb3ec7d1f43e0f80042bbec7d9f63e8fa001979f53e8fa1f47d000ccafa1f47d0fa3e80066b7c8f93e47c1f0003393e27c1f03e0f80019e1ef3dcf71ec7b000cfcf71ee7b8f63d8006847b0f63d87b1ec003453d47a9ea3d0f4001a41e83d0f41e87a000d2cf31e6798f23c80069c790f23c8791e4003513c4789e23c0f0001aa1e03c0f01e078000d5aef1de778004b2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row005 : Segment quarter 5 0 512 147087 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s005_000 s005_032) (Segment.join s005_064 s005_096)) (Segment.join (Segment.join s005_128 s005_160) (Segment.join s005_192 s005_224))) (Segment.join (Segment.join (Segment.join s005_256 s005_288) (Segment.join s005_320 s005_352)) (Segment.join (Segment.join s005_384 s005_416) (Segment.join s005_448 s005_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_000 : Segment quarter 6 0 32 19343 :=
  Segment.checked 0 32 19343 (readColumns 32 0x740e83a000269ba4749d200133dd53a8ea000994eb9d6758ea3a8006c5768ed3b4761d8003603b8771dc3b8ee001aedde3bcef1dc77000d6af01e0780f03c0006b0788f13c4781e0003553c8791e43c8f2001a95e63ccf31e479000d3ef41e87a0f43d0006997a8f53d47a1e800349bd87b1ec3d8f6001a35ee3dcf71ec7b000d0ef79ee7b8f63d8006817c4f83e07c1f00033dbe47c9f23e0f80019d1f43e8fa1f47d0f83e0010dcfa9f47d0fa3e87c1f0008677d8fb3ec7d1f43e0f800430bee7d9f63e8fa1f07c002169f83f0fc1f87e0fc3f0010a8fc9f87e0fc3f07e1f80084d7e8fd3f47e1f83f0fc2f0bc2709c1f07c007233f61901e0010fdfc0cc470fe0682317f4341153fc19888dfe0c8438ff862214)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_032 : Segment quarter 6 32 64 21298 :=
  Segment.checked 32 64 21298 (readColumns 32 0x56000187aba000c4561000624b3166598005135acb52d400289ade5b96e00144d742e8ba000a28bc1785e0005135f0be2f800289b026018000144985308c2000a24c498862000511634c631800287b226419000143995328ca000a18cc9986600050b670ce33800284b40681a000141da4348d2000a08d39a6698005026acd53540027fb5c6b9ae0013f1b2364d90009f4da9b46d0004f66e0dc37000279b766e9ba0013c1be37cdf0009d8e09c0700004e8710e23880027238e719c6001381ca394e50009b8e69cc730004d8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_064 : Segment quarter 6 64 96 14386 :=
  Segment.checked 64 96 14386 (readColumns 32 0x1b00012f8f60009b0870004f04980028227800146150000a54b200053a5d8002a530c00156998000ad0d40005766d8002c238c001641d4000b38f10005a67c0002d93f80016f20a000b8d0b0005ce888002eb45c0017823a000bcd230005ee948002fa4b80017f268000c05390006069f80030651000184292000c294e000618a980030e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_096 : Segment quarter 6 96 128 823 :=
  Segment.checked 96 128 823 (readColumns 32 0x4309610020e4f08010129c4007d1622003c0be1000000000000000000000000000000000000000000000000000000000000000000000000000000000540008984700047e2e000251)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_128 : Segment quarter 6 128 160 7101 :=
  Segment.checked 128 160 7101 (readColumns 32 0x4640e1002360808011d0484008f82a200480171002420d080123074400920402004942310024c130801260a44009385a20049c301002501a0801280e0400940782004a040100250220801271204009389a2004985110024a2b08012416c400918c02004846510023e3508011e1c04008d8ea2004647b10022c410801132204008811e200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_160 : Segment quarter 6 160 192 9580 :=
  Segment.checked 160 192 9580 (readColumns 32 0x250001371360009c4a20004e6548002752bc0013b96a0009e0bb0004f2608002783180013c1960009dcd00004ea6a800273368001389bc0009b8e30004d6738002673ac001319de000978f300c4b27b00c2523e8081259fa040909000244708181222a4180910a2120488010c02440087012200444091002260508011502c4008b81a200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_192 : Segment quarter 6 192 224 1606 :=
  Segment.checked 192 224 1606 (readColumns 32 0x150002270fc0011b89e00090c5c000498340002541c80012d8f6000984840004cc4600026a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_224 : Segment quarter 6 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_256 : Segment quarter 6 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_288 : Segment quarter 6 288 320 2893 :=
  Segment.checked 288 320 2893 (readColumns 32 0x2a4001369460009b49c0004d64b00026923c00133910000990800004c03c00025c1bc0012b8ca0009445a000494270002420fc0011b8580008a40200000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_320 : Segment quarter 6 320 352 8479 :=
  Segment.checked 320 352 8479 (readColumns 32 0x434231002181008010b074400850342004201710020e0a880105048400818202004040e1001fe068800fd02c4007d8142003e40a1001ec048800f3024400788122003b80910e9d40488b8e702447272012243380081251b8030944d90084ac6a80025b3400012f99800098cc80004cc618002682f8001351720009b0b40004da5700026d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_352 : Segment quarter 6 352 384 4035 :=
  Segment.checked 352 384 4035 (readColumns 32 0x37cad1001d2500800f02584007a91a2003e4851001fa3f0801001dc400818e22004186b1002103288010917c400858b42004305510021a2808010e12c4008788c20043c421002201e8801100e44008806a2004403110021e1708010f0a84008704c200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_384 : Segment quarter 6 384 416 1722 :=
  Segment.checked 384 416 1722 (readColumns 32 0x2880014792e000a148b0004f63f80026f1c4001318c00009544d0004881900022d000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_416 : Segment quarter 6 416 448 16391 :=
  Segment.checked 416 448 16391 (readColumns 32 0x5c000187ad6000c3d6600061cb100030e57400186ab0000c2d53000614a700030852400183288000c113e0006049c8002ff4cc0017ea5c000be9280005ec910002f347000177a2c000bb1100005ce848002e340c0016f1f8000b64f50005a8770002cf39c001649c0000b0cd800057a680002b631c0015797e000aa0b600054056000297)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_448 : Segment quarter 6 448 480 21404 :=
  Segment.checked 448 480 21404 (readColumns 32 0x774ee3b80025abb6769da0012e9d83b0ec00097eeb1d6758004c474ce93a400264ba2741d0001339ce39ce70009a4e59ca728004d6720e43900026db8a711c400137dc3384e10009c6e01c0700004e76f0de378002753726e1b80013b9b636cdb0009e2d99b26c8004f46bcd735c0027bb586b1ac0013e9a8350d40009fad29a4690004ff684d03400028133a6719c0014119a334cd000a0ccb19665800508648c932400284b1c6398e00142d8a314c5000a18c29846100050d604c0300002872fa5f17c00143d792f0bc000a1eba00030f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s006_480 : Segment quarter 6 480 512 18008 :=
  Segment.checked 480 512 18008 (readColumns 32 0x7fc2f106bfe170809ff0b4400ff8582007fc2b1003fe158805ff0a841aff0542157f82a10e3fa15088dfd0a8454fe0502317ec2611c3f61088fdfa3f4fd1f87e0fc3f07c1f00148cfc9f87e0fc3f07e1f80084d7e0fc3f07e1f83f0fc0042a3ee7d9f63e8fa001969f53e8fa1f47d000cc2fa1f47d0fa3e8006687ccf93e47c1f0003373e27c1f03e0f80019d1f03e0f81f07c000cf6f71ee7b8f63d8006817b4f63d87b1ec00343bd67a9ea3d0f4001a35e93d0f41e87a000d26f39e6798f23c800699794f23c8791e40034fbc6789e23c0f0001a91e13c0f01e078000d54ef9de778004af)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row006 : Segment quarter 6 0 512 147069 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s006_000 s006_032) (Segment.join s006_064 s006_096)) (Segment.join (Segment.join s006_128 s006_160) (Segment.join s006_192 s006_224))) (Segment.join (Segment.join (Segment.join s006_256 s006_288) (Segment.join s006_320 s006_352)) (Segment.join (Segment.join s006_384 s006_416) (Segment.join s006_448 s006_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_000 : Segment quarter 7 0 32 19430 :=
  Segment.checked 0 32 19430 (readColumns 32 0x738e739c0026b3a2741d0001345d33a4e9000998eb1d6758ea3a8006c8760ec3b0761d800361bb6769da3b0ec001af5dd3b8ee1dc77000d70ef9de778ee3b8006b3784f03c0781e000356bc6789e23c0f0001aa1e53c8f21e479000d44f39e6798f23c80069c7a4f43d07a1e80034bbd67a9ea3d0f4001a45ed3d8f61ec7b000d16f71ee7b8f63d8006847c0f83e07c1f00033f3e27c1f03e0f80019e1f33e4f91f07c0f83e0010e2fa1f47d0fa3e87c1f00086b7d4fa3e87d1f43e0f8004323ee7d9f63e8fa1f07c002179f83f0fc1f87e0fc3f0010aefc9f87e0fc3f07e1f8008507e8fd3f47e1f83f0fc2f0bc1f07c006253f61883400110dfb0d0478fe0682357f4341173fa1a089dfe0cc43eff064218)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_032 : Segment quarter 7 32 64 21277 :=
  Segment.checked 32 64 21277 (readColumns 32 0x55800187ab4000c415f000624b2164590005125a0b42d000289ada5b16c001451712e0b8000a28bb1765d8005145e8bd2f40028a2fe5f97e00144d83304c1000a24c39866180051162cc53140028831e6398e00143d93324c9000a1acb9966580050c66ccd3340028533c6799e001421a2344d1000a0cd31a6698005036a4d435000280b5a6b1ac0013f9b0360d80009f6d99b26c8004f86dcdb36c0027ab746e9ba0013c9bd378de0009dce01c0700004ea70ce138400273b8c719c600138dc9390e40009bce59ca728004da)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_064 : Segment quarter 7 64 96 14208 :=
  Segment.checked 64 96 14208 (readColumns 32 0x1980012d0ea00099c820004e64700027e26800144148000a44ae0005345b8002a230000155190000ac4d00005706c0002bf380001629ce000b2cee0005a27a8002d73ec0016e204000b85080005ca878002ea45400177236000bc9200005ec930002f94b00017e262000c01370006049e00030550400183a8e000c294c000618a880030d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_096 : Segment quarter 7 96 128 878 :=
  Segment.checked 96 128 878 (readColumns 32 0x4449010021a4c080108280400811502003ecb31001e25f88000000000000000000000000000000000000000000000000000000000000000000000000000002c0008543d00046c2a00024a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_128 : Segment quarter 7 128 160 7264 :=
  Segment.checked 128 160 7264 (readColumns 32 0x4680d1002380788011e0444008f826200484151002440c08012406c4009283c2004982110024e1208012809c400940542004a42e1002521888012a0d4400950722004a83d10025420880129114400948942004a04e1002502988012715c400928b820049061100246330801211b04008f8e2200474771002343e88011820c4008a112200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_160 : Segment quarter 7 160 192 9641 :=
  Segment.checked 160 192 9641 (readColumns 32 0x244001369320009c0a00004e6538002752b40013b9660009e0b90004f25f8002793140013c9940009e0cf0004ee6a000275364001399ba0009c4e20004dc7300026a3a8001331dc000988f20004ba7b0082573e4071281fa0409210002047e8181223441809112a120488010c0244008781220044409100226048801160284008c018200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_192 : Segment quarter 7 192 224 1528 :=
  Segment.checked 192 224 1528 (readColumns 32 0xf00021e0e0001190920008fc57000492318002521b80012c8f000097c810004c844800269)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_224 : Segment quarter 7 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_256 : Segment quarter 7 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_288 : Segment quarter 7 288 320 3001 :=
  Segment.checked 288 320 3001 (readColumns 32 0x2a8001369480009b09e0004d64c00026a24400133914000994830004c23d80025d1c80012c8d200094c5e00049a298002451140011d8680008bc1a00043a0000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_320 : Segment quarter 7 320 352 8370 :=
  Segment.checked 320 352 8370 (readColumns 32 0x430251002161108010a07c4008483820041c1910020c0b080104050400818242004040f1001fe070800fd0304007d8162003e00a1001ec048800f3024400788122003b8091001d604888ce70244647201223c384081229ba038930d90184a46a8002583440012e19a000980c90004c6620002662fc001341740009a8b50004d65800026c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_352 : Segment quarter 7 352 384 3793 :=
  Segment.checked 352 384 3793 (readColumns 32 0x1bc560800e827c4007712a2003d08c1001f0420800fc1f44007f8ec2004086f10020834880106190400840bc200424591002162988010c13c400860942004344510021c2088010e0f0400870702004383410021a1808010d0b040086052200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_384 : Segment quarter 7 384 416 1861 :=
  Segment.checked 384 416 1861 (readColumns 32 0x29800149138000a24900004fe420002741dc001340ce00096c550004961f0002370580010a800000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_416 : Segment quarter 7 416 448 16526 :=
  Segment.checked 416 448 16526 (readColumns 32 0x5c800187ada000c3d6900061cb200030e57c00186ab4000c3155000614a800030952c00183a8c000c15410006069d8003004d80017f260000bed2a0005f0928002f447c00178a32000bb5120005d2860002e5418001701fe000b6cf80005ac788002d13a8001661c6000b18db00057e698002b932c00159184000aacb90005465800029b)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_448 : Segment quarter 7 448 480 21398 :=
  Segment.checked 448 480 21398 (readColumns 32 0x778ef3bc002593b8771dc0012ddd93b0ec000978eb9d6758004c1750ea3a8002633a4749d200132dcf39ce70009a0e69cc730004d4728e53940026c38e719c6001375c4388e20009c2e09c0700004e46f8df37c002743766e9ba0013b1b8370dc0009deda1b46d0004f26c4d83600027b35c6b9ae0013e5aa354d50009f6d31a6698004fe68cd13440028033e6799e00140d9b334cd000a0acc19866000506650ca32800284320641900014298c318c6000a16c39866180050c60cc130400286afe5f97e0014397b2f4bd000a1cbb1765d80050f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s007_480 : Segment quarter 7 480 512 17914 :=
  Segment.checked 480 512 17914 (readColumns 32 0x7fc30108bfe178821ff0b4400ff8582007fc2b1003fe150801ff0a840eff8542107f82a10c3fc15087dfd0a444cfe05022e7f02711abf61188f1fa060484fc9f87e0fc3f07e1f8008497e0fc3f07e1f83f0fc004283ee7d9f63e8fa00195df63ecfb1f47d000cbafa9f47d0fa3e8006647ccf93e47c1f000335be47c9f23e0f80019c5f13e0f81f07c000ceef79ee7b8f63d80067e7b8f73dc7b1ec003423d87b1ec3d8f6001a29ea3d4f51e87a000d20f41e87a0f43d000696798f33cc791e40034e3c8791e43c8f2001a85e23c4f11e078000d4ef01e0780004ac)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row007 : Segment quarter 7 0 512 147089 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s007_000 s007_032) (Segment.join s007_064 s007_096)) (Segment.join (Segment.join s007_128 s007_160) (Segment.join s007_192 s007_224))) (Segment.join (Segment.join (Segment.join s007_256 s007_288) (Segment.join s007_320 s007_352)) (Segment.join (Segment.join s007_384 s007_416) (Segment.join s007_448 s007_480))))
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

