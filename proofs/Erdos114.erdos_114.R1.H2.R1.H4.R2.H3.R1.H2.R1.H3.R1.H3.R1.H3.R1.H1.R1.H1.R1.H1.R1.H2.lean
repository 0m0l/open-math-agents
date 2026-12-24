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
theorem s008_000 : Segment quarter 8 0 32 19531 :=
  Segment.checked 0 32 19531 (readColumns 32 0x734e63980026c39e739ce001351d23a4e900099eea9d4750004ca75ceb3ac751d400362bb2761d83b0ec001b01dc3b8ee1dc77000d76ef1de778ee3b8006b6780f03c0781e0003583c4789e23c0f0001aade43c8f21e479000d4af31e6798f23c8006a07a0f43d07a1e80034d3d47a9ea3d0f4001a51ec3d8f61ec7b000d1cf69ec7b0f63d8006887bcf73dc7b1ec00340be27c1f03e0f80019edf23e4f91f07c0f83e0010eaf99f27c8f83e07c1f00086e7d4fa3e87d1f43e0f8004343ec7d9f63e8fa1f07c002185f73ecfb1f47d0f83e0010b6fc1f87e0fc3f07e1f8008547e4fc3f07e1f83f0fc00426bf48a228509421704a002119fb0d01200087efe06a2387f035118bfa1a88a9fe0d0446ff06621c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_032 : Segment quarter 8 32 64 21251 :=
  Segment.checked 32 64 21251 (readColumns 32 0x54c00187ab0000c415d000622b116258800512598b32cc00289ad65a96a0014516f2dcb7000a28ba1745d0005145e0bc2f00028a2f85f17c00145181300c0000a26c298461000512624c431000288b1a6318c00144191320c8000a1eca9946500050d664cc33000285b386719c001425a0340d0000a0ed21a46900050569cd334c002813566a9aa001401ae35cd70009fad91b26c8004fa6d4da3680027bb706e1b80013d1bb374dd0009e0df1be6f8004ed704e038000274b88711c4001395c738ce30009c2e51ca728004dd)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_064 : Segment quarter 8 64 96 14026 :=
  Segment.checked 64 96 14026 (readColumns 32 0x17c0012a0de0009887d0004dc4500027a25400142140000a38aa00052e5980029f2f00015398a000ab8cd00056c6a8002bc370001619c8000b24eb00059e790002d43e00016d1fe000b7d050005c8860002e844800176230000bc11e0005e8920002f84a40017da5e000bf9340006029d0003044fc00183a88000c2549000616a700030d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_096 : Segment quarter 8 96 128 937 :=
  Segment.checked 96 128 937 (readColumns 32 0x4588b1002244908010e26440084942200410aa1001fa5a0800f33044000000000000000000000000000000000000000000000000000000000000000000000000000003100045826000243)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_128 : Segment quarter 8 128 160 7421 :=
  Segment.checked 128 160 7421 (readColumns 32 0x4680c1002380708011e03c40090022200484141002460b0801240644009303820049c1e10025010880129094400950502004a82b1002561788012b0c84009606c2004b03a1002581f08012c1084009588c2004ac4b10025427880129150400940b220049c5d10024c310801241a0400910da2004807210023c3c08011c1f84008c908200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_160 : Segment quarter 8 160 192 9717 :=
  Segment.checked 160 192 9717 (readColumns 32 0x23c0013612c0009bc9e0004e4528002752ac0013b9640009e4b80004f45e80027a30c0013d1900009e8ce0004f2698002773600013a9b80009cce10004e07280026d3a4001349da000994f10004c27a80025b3e40512a9f80389390002048c8181023c41809117a120488790c0244008781220044409100228048801160284008c016200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_192 : Segment quarter 8 192 224 1428 :=
  Segment.checked 192 224 1428 (readColumns 32 0x28002110c0001158860008e85200048a2f80024f1a80012b0ea0009747e0004c643800267)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_224 : Segment quarter 8 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_256 : Segment quarter 8 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_288 : Segment quarter 8 288 320 3084 :=
  Segment.checked 288 320 3084 (readColumns 32 0x2b00013614c0009b0a00004d64d00026a24c00134118000994850004c43e80025f1d40012d0d80009546200049e2b80024812c0011f8760008d02600044a0000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_320 : Segment quarter 8 320 352 8275 :=
  Segment.checked 320 352 8275 (readColumns 32 0x42828100214120801090844008403c2004181b10020a0c08010405840081026200400111001fc078800fc0344007d0182003e00b1001ec050800f3024400788122003b8091001d6048850e8024452720122353840911f9bc04091cda01c49c6b00a2543480012c99c000974ca0004c262800264300001331780009a0b70004d45880026b)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_352 : Segment quarter 8 352 384 3555 :=
  Segment.checked 352 384 3555 (readColumns 32 0xdd2ac4007313c2003b4931001e4458800f720c4007d0f62003f475100200370801021a0400820c42004185d1002102b8801091484008509a20042c491002162208010c0fc40086076200430371002181988010b0bc40085856200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_384 : Segment quarter 8 384 416 1990 :=
  Segment.checked 384 416 1990 (readColumns 32 0x2a80014b140000a3495000506448002791f0001368dc0009805d0004a4240002400ac00113000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_416 : Segment quarter 8 416 448 16654 :=
  Segment.checked 416 448 16654 (readColumns 32 0x5d000187ade000c3d6b00061cb300030e58400186ab8000c3157000616a900030953400183a90000c19430006069f0003014e00017fa66000bf12d0005f2938002f648400179236000bb9150005d6878002e642400171204000b74fb0005b07a0002d33b4001671cc000b20de0005846b8002bc3380015a98c000ab8bd00054c5a00029e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_448 : Segment quarter 8 448 480 21382 :=
  Segment.checked 448 480 21382 (readColumns 32 0x77cef3bc00257bba771dc0012d1da3b4ed000972ec1d8760004be758eb3ac00261ba6749d2001321d03a0e800099ae71ce738004d172ce53940026b390721c8001369c5388e20009bce11c2708004e26fcdf37c002733786f1bc0013a9b9370dc0009dadb1b66d8004f16ccd93640027a35e6b9ae0013ddac358d60009f4d41a86a0004fc694d23480027fb42681a00014059d338ce000a06cc99866000505654ca32800283b22641900014258d318c6000a14c49886200050b614c230800286302601800014357d2f8be000a1cbc1785e00050e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s008_480 : Segment quarter 8 480 512 17823 :=
  Segment.checked 480 512 17823 (readColumns 32 0x7f83110a3fe180831ff0b8400ff85a2007fc2c1003fe158801ff0a8400ff85420b7f829109bfc14886dfd0a4444fe85022a7f027118bf61288e1fb08047efd1fa7e8fc3f07e1f8008467e4fc3f07e1f83f0fc004263f07e1f83f0fc00194df73ecfb1f47d000cb4fa9f47d0fa3e8006607d0fa3e87d1f400333be67c9f23e0f80019b5f13e0f81f07c000ce8f81f07c0f83e00067a7b8f73dc7b1ec003403da7b1ec3d8f6001a1deb3d4f51e87a000d1af49e87a0f43d00069379cf33cc791e40034c3ca791e43c8f2001a79e33c4f11e078000d48f09e0780004a9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row008 : Segment quarter 8 0 512 147074 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s008_000 s008_032) (Segment.join s008_064 s008_096)) (Segment.join (Segment.join s008_128 s008_160) (Segment.join s008_192 s008_224))) (Segment.join (Segment.join (Segment.join s008_256 s008_288) (Segment.join s008_320 s008_352)) (Segment.join (Segment.join s008_384 s008_416) (Segment.join s008_448 s008_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_000 : Segment quarter 9 0 32 19633 :=
  Segment.checked 0 32 19633 (readColumns 32 0x72ce53940026db9c739ce001359d13a0e80009a4e99d2748004cd758eb3ac751d4003643b0761d83b0ec001b0ddb3b4ed1d876000d7cee9dc770ee3b8006b977cef3bc771dc00359bc2781e03c0f0001ab9e33c4f11e078000d50f29e4790f23c8006a379cf33cc791e40034ebd27a1e83d0f4001a5deb3d4f51e87a000d22f69ec7b0f63d80068b7b8f73dc7b1ec00342be07c1f03e0f80019fdf13e0f81f07c000cf0f99f27c8f83e07c1f0008727d0fa3e87d1f43e0f800435bea7d1f43e8fa1f07c002195f63ecfb1f47d0f83e0010bcfc1f87e0fc3f07e1f8008577e4fc3f07e1f83f0fc00428bf47e9fa3f0fc1f87e1785e0f83e003129fa0cc1b000886fd86c0380043c7f03611abfa1b08b9fd0d444eff068220)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_032 : Segment quarter 9 32 64 21230 :=
  Segment.checked 32 64 21230 (readColumns 32 0x544001872ac000c415b000622af95e57800512590b22c800289ad25a1680014516d2d8b6000a28b91725c8005155d8bb2ec0028a2f45e97a0014517f2fcbf000a28c19826080051361cc330c002893166298a0014458f31cc7000a20c99926480050e65ccb32c002863366699a00142d9e33ccf000a12d11a268800506698d334c002823526a1a8001405ad358d60009fed81b06c0004fc6ccd93640027cb6c6d9b60013d9ba374dd0009e4de9bc6f0004ef700e038000275b86709c200139dc638ce30009c6e49c8720004df)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_064 : Segment quarter 9 64 96 13837 :=
  Segment.checked 64 96 13837 (readColumns 32 0x160001268d2000974770004d44280027524000140136000a28a60005265780029c2e000152182000aacc9000566688002ba364001601c2000b18e8000598778002d23d80016c1f8000b75030005c4848002e643c00175a2a000bbd1b0005e6908002f749c0017d258000bf5320006009b8003034f000183284000c2147000614a600030c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_096 : Segment quarter 9 96 128 1041 :=
  Segment.checked 96 128 1041 (readColumns 32 0x4688510022e4608011424c4008793420042ca210020a558800fe2d44007a1842000000000000000000000000000000000000000000000000000000000000000000000000002100043e2100023b)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_128 : Segment quarter 9 128 160 7573 :=
  Segment.checked 128 160 7573 (readColumns 32 0x46c0b10023a0608011f03840090020200488121002480a08012505c400938342004a01c1002520f88012a0884009584c2004b0291002581608012d0c0400968682004b43710025c1d88012e0fc400968862004b4481002582608012c140400958aa2004a85a1002522f880127190400930d22004906e1002443a0801201e44008e8fe200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_160 : Segment quarter 9 160 192 9781 :=
  Segment.checked 160 192 9781 (readColumns 32 0x230001359280009b89b0004e4510002752a40013b9600009e4b60004f45e00027b3040013d98e0009eccc0004f4688002793580013b9b60009d4e00004e6720002703a0001361da0009a4f10004c87a00025f3e00312c9f803094cff01c496810102434180811c2120488ad0c02442a8781220044409100228048801160244008c014200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_192 : Segment quarter 9 192 224 1337 :=
  Segment.checked 192 224 1337 (readColumns 32 0x94001118780008d44d0004822d80024b1980012a0e200096c7b0004c242000266)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_224 : Segment quarter 9 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_256 : Segment quarter 9 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_288 : Segment quarter 9 288 320 3200 :=
  Segment.checked 288 320 3200 (readColumns 32 0x2b4001359500009aca20004d44e0002692540013411e000998880004c6400002601e00012e0de00095c660004a22d80024b13c001218840008e430000458080002170000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_320 : Segment quarter 9 320 352 8167 :=
  Segment.checked 320 352 8167 (readColumns 32 0x4242a1002101388010708c400830402004141d1002080d08010305c4008082a200400121001fc080800fc0384007d01a2003e00b1001ea050800f3028400788122003b8091001d6048800e80244387281222d3840911c9bc048908da0204926b80c25034c0312a99e000968cb0004bc630002613080013217a000998b80004d05980026a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_352 : Segment quarter 9 352 384 3323 :=
  Segment.checked 352 384 3323 (readColumns 32 0x6d9522003949c1001d6490800f12244007a9022003e47a1001f8398800fe1b4400808ce20040c611002082d880106158400838a22004204c1002122388010910c4008507c2004283a1002141b08010a0c84008485c200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_384 : Segment quarter 9 384 416 2101 :=
  Segment.checked 384 416 2101 (readColumns 32 0x2b80014c948000a449a00050e4700027d208001390e8000998640004b0288002470e400119000000000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_416 : Segment quarter 9 416 448 16784 :=
  Segment.checked 416 448 16784 (readColumns 32 0x5d8001872e2000c396d00061cb400030e58c00186abe000c315a000616aa80030954000184296000c1945000608a00003024ec0017fa6a000bf52f0005f4950002f749000179a3c000bc1180005d8890002e842c0017220a000b7cfe0005b47b8002d53c0001681d2000b28e20005886d0002be3480015c194000ac4c10005525c0002a2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_448 : Segment quarter 9 448 480 21381 :=
  Segment.checked 448 480 21381 (readColumns 32 0x780f03c0002563bc779de0012c5dc3b8ee00096eec9d8760004bc75ceb3ac00260ba8751d4001319d23a4e9000994e79ce738004cf730e639800269b94729ca001361c738ce30009b8e21c4710004e0704e03800027237c6f9be0013a1bb374dd0009d6db9b66d8004ef6d0da368002793626c1b00013d5ad358d60009f0d51aa6a8004fb698d334c0027eb46689a20014019f33ccf000a04cd99a6680050465ccb32c00283326649920014218f31cc7000a12c598a6280050a61cc330c00286306609820014317f2fcbf000a1abd17a5e80050e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s009_480 : Segment quarter 9 480 512 17726 :=
  Segment.checked 480 512 17726 (readColumns 32 0x7f83310c3fe188841ff0bc40eff85c2007fc2c1003fe158801ff0a8400ff8522037f829107bfc14885dfe0a043cfe8502267f027116bf81288d1fb088476fd0322427e4fc3f07e1f83f0fc00424bf07e1f83f0fc00193df73ecfb1f47d000cacfb1f67d8fa3e80065d7d4fa3e87d1f400331be67c9f23e0f80019a9f23e4f91f07c000ce0f89f07c0f83e0006777bcf73dc7b1ec0033ebda7b1ec3d8f6001a0dec3d8f61ec7b000d12f51ea7a8f43d00068f7a0f43d07a1e80034abcc799e63c8f2001a6de43c8f21e479000d42f11e2788004a6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row009 : Segment quarter 9 0 512 147114 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s009_000 s009_032) (Segment.join s009_064 s009_096)) (Segment.join (Segment.join s009_128 s009_160) (Segment.join s009_192 s009_224))) (Segment.join (Segment.join (Segment.join s009_256 s009_288) (Segment.join s009_320 s009_352)) (Segment.join (Segment.join s009_384 s009_416) (Segment.join s009_448 s009_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_000 : Segment quarter 10 0 32 19724 :=
  Segment.checked 0 32 19724 (readColumns 32 0x728e53940026eb9a731cc001365cf39ce70009a8e91d2748004cf754ea3a8751d400365bae759d63a8ea001b19d93b0ec1d876000d82ee1dc770ee3b8006bc778ef3bc771dc0035b3c0781e03c0f0001ac5e23c4f11e078000d56f21e4790f23c8006a6798f33cc791e4003503d07a1e83d0f4001a69ea3d4f51e87a000d28f61ec7b0f63d80068e7b4f63d87b1ec003443de7b9ee3d8f6001a09f03e0f81f07c000cf8f91f27c8f83e07c1f0008757ccf93e47c1f03e0f800437bea7d1f43e8fa1f07c0021a1f63ecfb1f47d0f83e0010c4fb9f67d8fa3e87c1f00085b7e0fc3f07e1f83f0fc0042a3f27e1f83f0fc1f87e0f83e002935fa0c82400088cfd86c0a0004407f03711cbf81b88c9fd0d8454fe86a223)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_032 : Segment quarter 10 32 64 21196 :=
  Segment.checked 32 64 21196 (readColumns 32 0x53c001872a6000c3d58000622ae800312588b12c400289acc599660014516b2d4b5000a28b796e5b8005155d0ba2e80028aaf05e1780014557d2f8be000a28c098060000514614c230800289b12621880014498d318c6000a20c89906400050f654ca32800287332661980014319c338ce000a14d01a068000508690d234800282b4e699a600140dab354d5000a00d71ae6b8004fe6c8d93640027db6a6d1b40013ddb8370dc0009e8dd9ba6e8004f16f8df37c00276b82701c00013a5c4388e20009cae39c6718004e1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_064 : Segment quarter 10 64 96 13641 :=
  Segment.checked 64 96 13641 (readColumns 32 0x140001230c400095c720004c83f8002712300013e12e000a18a100051e558002982d40015017a000aa0c6000560670002b73580015f1ba000b10e5000594760002d03cc0016a9f2000b6d000005c0830002e443000174a24000bb5180005e28f0002f54900017ca54000bf12f0005fe9a8003024e800182a7e000c1d44000614a500030c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_096 : Segment quarter 10 96 128 1114 :=
  Segment.checked 96 128 1114 (readColumns 32 0x47881100238438801182344008a9282004449b100218518801062b04007f96c2003d4c31000000000000000000000000000000000000000000000000000000000000000000000000001b800231)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_128 : Segment quarter 10 128 160 7709 :=
  Segment.checked 128 160 7709 (readColumns 32 0x46c0a10023a0588011f0344009081e20048c1110024809880126054400938302004a41a1002540e88012b080400960462004b42710025c1508012e0b4400978622004bc3510025e1c08012f0f0400978802004bc4510025e2488012e134400968a42004b0561002562d88012a180400948ca20049c6a10024a378801231d4400908f6200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_160 : Segment quarter 10 160 192 9830 :=
  Segment.checked 160 192 9830 (readColumns 32 0x224001349220009b4990004e25000027429c0013b95c0009e4b40004f45d00027b3000013e18a0009f0cb0004f66800027a3540013c9b40009dcdf0004ea7180027239c001379d80009b0f00004ce7a0002633dc0012f1f6020960ff01c4a281010249414081202120408d10c02444a8701220044409100228048801160244008c812200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_192 : Segment quarter 10 192 224 1256 :=
  Segment.checked 192 224 1256 (readColumns 32 0x580010c86a0008bc4700047a2b000248188001288da000960770004be40800264)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_224 : Segment quarter 10 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_256 : Segment quarter 10 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_288 : Segment quarter 10 288 320 3288 :=
  Segment.checked 288 320 3288 (readColumns 32 0x2bc001349520009a8a40004d44f00026925c001341220009988a0004c8418002601ec0012e8e4000960690004a62f80024d1500012308e0008f437000462100002210000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_320 : Segment quarter 10 320 352 8043 :=
  Segment.checked 320 352 8043 (readColumns 32 0x41c2d10020e14880106098400828442004101f1002060e0801020644008002e2003fc141001fa090800fb0404007c81c2003dc0c1001ea058800f3028400780142003b8091001d6048800e802440072812223388091189bc0488f0db0244886b81024b34c061289a0000958cb0004b66380025f30c0013117c000990b90004cc5a000268)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_352 : Segment quarter 10 352 384 3091 :=
  Segment.checked 352 384 3091 (readColumns 32 0x368a81001c64d8800ea244400779102003d0801001ee3c8800fa1c84007e8d82003fc6510020230080103168400820aa2004145010020c25880107118400840842004203d1002101c8801080d440084062200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_384 : Segment quarter 10 384 416 2269 :=
  Segment.checked 384 416 2269 (readColumns 32 0x2c80014e952000a509e0005164980028121c0013b8f40009ac6b0004bc2c80024e1100011e04400087c00000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_416 : Segment quarter 10 416 448 16910 :=
  Segment.checked 416 448 16910 (readColumns 32 0x5e0001872e6000c396f00061cb500030d59800186ac2000c315c000616ab80030a5480018429a000c1d4800060aa10003034f400180270000bf9320005f6960002f84980017aa42000bc51b0005dc8a0002ea43800172a10000b85010005b87d0002d73cc001691d8000b34e500058e6e8002c13540015d19a000accc50005585e0002a5)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_448 : Segment quarter 10 448 480 21366 :=
  Segment.checked 448 480 21366 (readColumns 32 0x784f03c000254bbe779de0012b9dd3b8ee000968ed1da768004b9760ec3b00025f3aa751d400130dd33a4e9000990e81d0740004cc738e739c00268b96729ca001355c8390e40009b4e29c4710004de708e13840027137e6f9be001395bc378de0009d2dc9b86e0004ed6d8db36c002783646c9b20013cdaf35cd70009ecd59aa6a8004f96a0d43500027e348691a40013f9a1340d0000a00ce99c67000503664cc33000282b2a6519400141991320c8000a10c698c63000509624c431000285b0a6118400143181300c0000a1abe17c5f00050d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s010_480 : Segment quarter 10 480 512 17653 :=
  Segment.checked 480 512 17653 (readColumns 32 0x7f83410e3fc190851ff0c0418ff85c2007fc2d1003fe158801ff0a8400ff8522007fc29104bfc140849fe0a0434fe84e2217f427114bf81288c1fb08c46efd03c23e7e8fd3f47e1f800322bf27e1f83f0fc001931f83f0fc1f87e000ca4fb1f67d8fa3e8006597d4fa3e87d1f4003303e87d1f43e8fa001999f33e4f91f07c000cdaf89f07c0f83e0006737c0f83e07c1f00033d3dc7b9ee3d8f6001a01ed3d8f61ec7b000d0cf59ea7a8f43d00068c7a4f43d07a1e8003493ce799e63c8f2001a61e53c8f21e479000d3cf19e2788004a3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row010 : Segment quarter 10 0 512 147090 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s010_000 s010_032) (Segment.join s010_064 s010_096)) (Segment.join (Segment.join s010_128 s010_160) (Segment.join s010_192 s010_224))) (Segment.join (Segment.join (Segment.join s010_256 s010_288) (Segment.join s010_320 s010_352)) (Segment.join (Segment.join s010_384 s010_416) (Segment.join s010_448 s010_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_000 : Segment quarter 11 0 32 19820 :=
  Segment.checked 0 32 19820 (readColumns 32 0x724e43900026fb96729ca00136dce39ce70009aee89d0740004d274ce93a400266bac759d63a8ea001b21d83b0ec1d876000d86ed9da768ec3b0006be774ee3b8771dc0035cbbe779de3b8ee001ad1e13c0f01e078000d5cf19e2788f03c0006a9794f23c8791e400351bce799e63c8f2001a75e93d0f41e87a000d2ef59ea7a8f43d0006917b0f63d87b1ec00345bdc7b9ee3d8f6001a15f03e0f81f07c000cfef89f07c0f83e0006797ccf93e47c1f03e0f8004393e87d1f43e8fa1f07c0021b1f53e8fa1f47d0f83e0010cafb1f67d8fa3e87c1f00085e7dcfb3ec7d1f43e0f80042c3f07e1f83f0fc1f87e002145f93f0fc1f87e0fc3f0bc2f07c1f001894fd06c0e0004437ec380300021e3f81c08d5fd0e045cfe86e227)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_032 : Segment quarter 11 32 64 21163 :=
  Segment.checked 32 64 21163 (readColumns 32 0x53000186aa2000c3d56000620ad800312580b02c000289ac859164001451692d0b4000a28b696c5b0005155c8b92e40028aaec5d9760014557a2f4bd000a2abf97e5f80051460cc130400289b0e619860014498b314c5000a22c798e6380051064cc932400287b2e659960014359b334cd000a16cf19e67800509688d134400283b4c699a6001411a9350d4000a04d61ac6b0004ff6c0d83600027e3666c9b20013e5b636cdb0009ecdd1ba6e8004f36f4de37800277b80701c00013adc3384e10009cee31c6718004e3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_064 : Segment quarter 11 64 96 13447 :=
  Segment.checked 64 96 13447 (readColumns 32 0x11c0011f8b60009406c0004be3d00026c21c0013b924000a089d000518538002952c40014e974000a94c200055a658002b43480015d9b4000b04e1000590748002ce3c0001699ec000b64fd0005bc818002e342800173a20000bb1160005e08e0002f44840017ba4e000bed2d0005fc990003014e00018227a000c1d42000612a380030b)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_096 : Segment quarter 11 96 128 1254 :=
  Segment.checked 96 128 1254 (readColumns 32 0x4887c1002404108011d2204008d11e200458951002244e88010d2944008395a200400b81001ec6208000000000000000000000000000000000000000000000000000000000000000000000015000226)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_128 : Segment quarter 11 128 160 7846 :=
  Segment.checked 128 160 7846 (readColumns 32 0x46c0a10023a058801200304009081a20048c0f10024a088801270504009402c2004a8191002560d88012c078400968422004b82410025e140801300ac4009805c2004c4321002621b0801310e84009887c2004c442100262230801301284009809c2004bc5310025c2c08012d170400960c22004a866100252358801271c4400928ec200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_160 : Segment quarter 11 160 192 9897 :=
  Segment.checked 160 192 9897 (readColumns 32 0x2180013411c0009b0960004e04f0002732940013b1580009e4b20004f45c00027c2f80013e1880009f4c90004f86780027c3500013d9b20009e4dd0004ee71000275398001391d60009b8ef0004d6798002663dc001311f6000970fe0144ac8100e24f414081232100408f10b0204608701221e44409100228040801160244008c812200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_192 : Segment quarter 11 192 224 1147 :=
  Segment.checked 192 224 1147 (readColumns 32 0x560008a04000047028000244178001270d2000958740004ba3e800263)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_224 : Segment quarter 11 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_256 : Segment quarter 11 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_288 : Segment quarter 11 288 320 3379 :=
  Segment.checked 288 320 3379 (readColumns 32 0x2c0001341560009a4a50004d250000269264001341260009988c0004c8428002611f40012f0ea0009686d0004aa3180024f160001240980009003e00046c158002280078000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_320 : Segment quarter 11 320 352 7945 :=
  Segment.checked 320 352 7945 (readColumns 32 0x4183010020a160801050a04008204a20040c221002040f08010106c400800302003f8161001f8098800fb0444007c81e2003dc0d1001ea060800f302c400780142003b80a1001d6048800e802440072812213388091141be0488d4db02447e6c010246350071269a002894ccc0004b06400025c3100012f97e000988ba0004ca5a800266)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_352 : Segment quarter 11 352 384 2868 :=
  Segment.checked 352 384 2868 (readColumns 32 0x1b0538800e22684007491e2003b8871001e43f8800f61dc4007c8e22003ec6a1001fa320800ff178400808b220040854100208278801041284008288a2004184010020c1e0801060e040083068200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_384 : Segment quarter 11 384 416 2394 :=
  Segment.checked 384 416 2394 (readColumns 32 0x2d80015015a000a60a300051e4c0002852300013d8fe0009c0710004c630800255134001220640008b400000000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_416 : Segment quarter 11 416 448 17029 :=
  Segment.checked 416 448 17029 (readColumns 32 0x5e800186aec000c357100061cb600030d5a000186ac6000c315e000616ac80030a55000184a9e000c1d4a00060aa28003034fc00180a74000bfd340005f8978002f94a40017b246000bcd1d0005de8b8002eb44400173a14000b8d040005bc7e8002d93d80016a1de000b3ce8000592700002c33640015e9a2000ad8c800055e600002a8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_448 : Segment quarter 11 448 480 21352 :=
  Segment.checked 448 480 21352 (readColumns 32 0x788f13c4002533c0781e00012adde3bcef000962ed9da768004b6764ec3b00025dbae759d6001301d43a8ea00098ae91d2748004ca73ce739c00267398731cc00134dc9390e40009aee39c6718004db710e23880026fb82701c000138dbe37cdf0009cedd1ba6e8004eb6dcdb36c002773686d1b40013c5b0360d80009e8d69ac6b0004f76a8d53540027d34c699a60013f5a2344d10009fecf99e6780050166ccd33400281b2e6599600141593324c9000a0ec798e6380050862cc53140028530e6198600142d83304c1000a18bf17e5f80050d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s011_480 : Segment quarter 11 480 512 17551 :=
  Segment.checked 480 512 17551 (readColumns 32 0x7f83510fbfc198861fe0c4420ff8602057fc2e1003fe160801ff0ac400ff8522007fc281003fc140835fe09c42afe84e21d7f426112bf81288b1fc090466fd84223a7e819120bf27e1f83f0fc001921f83f0fc1f87e000c9efb9f67d8fa3e8006557d8fb3ec7d1f40032e3ea7d1f43e8fa00198df33e4f91f07c000cd2f91f27c8f83e0006707c0f83e07c1f00033b3de7b9ee3d8f60019f1ed3d8f61ec7b000d06f61ec7b0f63d8006897a8f53d47a1e800347bd07a1e83d0f4001a55e63ccf3000934f21e4790004a0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row011 : Segment quarter 11 0 512 147092 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s011_000 s011_032) (Segment.join s011_064 s011_096)) (Segment.join (Segment.join s011_128 s011_160) (Segment.join s011_192 s011_224))) (Segment.join (Segment.join (Segment.join s011_256 s011_288) (Segment.join s011_320 s011_352)) (Segment.join (Segment.join s011_384 s011_416) (Segment.join s011_448 s011_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_000 : Segment quarter 12 0 32 19912 :=
  Segment.checked 0 32 19912 (readColumns 32 0x71ce338c00271394729ca001375cd398e60009b2e79ce738004d5748e93a4002683a8751d43a8ea001b2dd73aceb1d475000d8cec9d8760ec3b0006c1770ee3b8771dc0035e3bc779de3b8ee001adde03c0f01e078000d62f11e2788f03c0006ac790f23c8791e4003533cc799e63c8f2001a81e83d0f41e87a000d34f51ea7a8f43d0006957b0f63d87b1ec00347bda7b1ec3d8f6001a21ef3dcf71ec7b000d04f81f07c0f83e00067c7c8f93e47c1f03e0f80043abe67c9f23e0f81f07c0021bdf43e8fa1f47d0f83e0010d0fb1f67d8fa3e87c1f0008627dcfb3ec7d1f43e0f80042dbf07e1f83f0fc1f87e002151f93f0fc1f87e0fc3f07c1f00149cfd06a120004477ec38058002203f61c08e5fc0e0464fe87022a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_032 : Segment quarter 12 32 64 21131 :=
  Segment.checked 32 64 21131 (readColumns 32 0x5280018629e000c3954000620ac800311574ae2b800289ac458962001451672ccb3000a28b596a5a8005155c0b82e00028aae85d174001455782f0bc000a2abe97c5f000515604c03000028a30a6118400144d89310c4000a24c698c63000511644c83200028832a6519400143999330cc000a18ce19c6700050a680d034000284348691a4001419a734cd3000a06d59aa6a8005016b8d735c0027f3646c9b20013edb5368da0009f0dc1b86e0004f56ecdd37400278b7c6f9be0013b5c1380e00009d4e21c4710004e6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_064 : Segment quarter 12 64 96 13240 :=
  Segment.checked 64 96 13240 (readColumns 32 0xf40011b0a8000928650004b23a0002672080013991c0009f899000510518002912b40014d16c000a88bf000554638002b133c0015c1ae000afcde00058a730002cb3b4001689e6000b58fa0005b8800002e141c00172a1a000ba9130005dc8c8002f247c0017b24a000be92a0005fa980003004d400181a74000c1940000610a280030a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_096 : Segment quarter 12 96 128 1390 :=
  Segment.checked 96 128 1390 (readColumns 32 0x498771002483e88012120c4008f11220046c9010022e4b8801132784008714c200424af1002025c8800f7318400000000000000000000000000000000000000000000000000000000000000000000a800215)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_128 : Segment quarter 12 128 160 7973 :=
  Segment.checked 128 160 7973 (readColumns 32 0x46c0910023c0508012002c400910182004900e10024c08080127048400948282004a8171002580c88012d0704009703e2004bc22100260128801310a4400990582004c830100264198801330dc400998762004cc3f1002662188013211c400990962004c4501002602a08012f164400970ba2004b4621002583388012a1b4400940e4200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_160 : Segment quarter 12 160 192 9958 :=
  Segment.checked 160 192 9958 (readColumns 32 0x20c001331180009ac940004de4d80027328c0013b1520009e0b00004f45b00027c2f00013e9840009f8c80004fc6680027d3480013e1ae0009ecdc0004f2708002773940013a1d40009c4ee0004dc7900026a3d8001329f4000980fe0084b48080c2544140712621004090d0b0204728701022b4440810aa28040801170204008c812200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_192 : Segment quarter 12 192 224 1076 :=
  Segment.checked 192 224 1076 (readColumns 32 0x3e00087c3900046425800240164001250ca00094c700004b43d000261)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_224 : Segment quarter 12 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_256 : Segment quarter 12 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_288 : Segment quarter 12 288 320 3483 :=
  Segment.checked 288 320 3483 (readColumns 32 0x2c80013315800099ca70004d05080026826c0013392a0009988e0004c8438002622000012f8f000096c700004ae33800251170001258a200090c440004741980022e0640010e0000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_320 : Segment quarter 12 320 352 7821 :=
  Segment.checked 320 352 7821 (readColumns 32 0x41033100208178801030ac4008184e20040824100202108801000744007f8342003f4181001f80a8800fa04c4007c0202003d80f1001e8068800f2030400780162003b80a1001d6050800e8024400728142003880a10e1be0508b4dc0244706c012241354081241a203893ccd00c4a8648002593140012e180000980bc0004c45b800265)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_352 : Segment quarter 12 352 384 2654 :=
  Segment.checked 352 384 2654 (readColumns 32 0xd72944007013020039c8e1001d8428800f01f44007a0ec2003dc6f1001f4348800fc18c4007f0ba2003fc58100202290801021344008189020040c441002081f8801040ec4008206e200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_384 : Segment quarter 12 384 416 2547 :=
  Segment.checked 384 416 2547 (readColumns 32 0x2e800151962000a6ca70005244e0002892440013f90a0009d0770004d03400025b1580012587c0008dc1600042a00000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_416 : Segment quarter 12 416 448 17149 :=
  Segment.checked 416 448 17149 (readColumns 32 0x5f0001862f0000c357300061ab700030d5a800186aca000c3160000616ad80030a55c00184aa2000c1d4c00060ca380030450800181278000bfd370005fa988002fa4b00017ba4c000bd1200005e08d0002ed45000174a1a000b91070005c0800002db3e40016b1e4000b44eb000596720002c63700015f9a8000ae4cc000564618002ab)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_448 : Segment quarter 12 448 480 21337 :=
  Segment.checked 448 480 21337 (readColumns 32 0x78cf13c400251bc2781e00012a1df3bcef00095cee1dc770004b3768ed3b40025c3b0761d80012f5d53a8ea000984e99d2748004c7740e83a00026639a731cc001341cb394e50009aae41c8720004d9714e23880026eb84709c2001385bf37cdf0009cade1bc6f0004e86e4dc3700027636a6d1b40013bdb2364d90009e6d79ae6b8004f66acd53540027c3506a1a80013eda4348d20009fcd01a068000500674ce338002813326619800141195328ca000a0cc899064000507634c631800284b126218800142985308c2000a16c01806000050c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s012_480 : Segment quarter 12 480 512 17455 :=
  Segment.checked 480 512 17455 (readColumns 32 0x7f436111bfc1a8871fe0cc428ff06220b7fc2f1003fe168801ff0ac400ff8542007fc281003fc140815fe09c420ff04e2197f4261103fa1288a1fc09045efd8442367e81d11ebf2080911f83f0fc000896fb9f67d8004527d8fb3ec7d1f40032c3ea7d1f43e8fa00197df43e8fa1f47d000cccf91f27c8f83e00066c7c4f83e07c1f000339be07c1f03e0f80019e5ee3dcf71ec7b000cfef61ec7b0f63d8006857acf53d47a1e800345bd27a1e83d0f4001a45e73ccf300092ef29e47900049d)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row012 : Segment quarter 12 0 512 147126 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s012_000 s012_032) (Segment.join s012_064 s012_096)) (Segment.join (Segment.join s012_128 s012_160) (Segment.join s012_192 s012_224))) (Segment.join (Segment.join (Segment.join s012_256 s012_288) (Segment.join s012_320 s012_352)) (Segment.join (Segment.join s012_384 s012_416) (Segment.join s012_448 s012_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_000 : Segment quarter 13 0 32 20016 :=
  Segment.checked 0 32 20016 (readColumns 32 0x718e338c00272390721c8001381cb394e50009b6e71ce738004d7744e83a0002693a6749d23a0e8001b39d63aceb1d475000d92ec1d8760ec3b0006c4768ed3b4761d80035fbba771dc3b8ee001ae9df3bcef1dc77000d68f09e0780f03c0006af78cf13c4781e000354bca791e43c8f2001a8de73ccf31e479000d3cf49e87a0f43d0006987acf53d47a1e8003493d87b1ec3d8f6001a31ee3dcf71ec7b000d0af81f07c0f83e00067f7c4f83e07c1f00033cbe47c9f23e0f81f07c0021c9f43e8fa1f47d0f83e0010d8fa9f47d0fa3e87c1f0008657d8fb3ec7d1f43e0f80042fbee7d9f63e8fa1f07c002161f83f0fc1f87e0fc3f0010a2fc9f87e0fc3f07e1f86e1b85e1783e0f800e4a7e83807400221bf61c81e0010f1fc0e446afe07222e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_032 : Segment quarter 13 32 64 21097 :=
  Segment.checked 32 64 21097 (readColumns 32 0x51c00186298000c395100061eab00031156cad2b4002892c05816000144d642c8b2000a28b49685a0005155b4b62d80028b2e45c972001459762ecbb000a2cbd97a5e8005155fcbf2fc0028ab06609820014518730cc3000a26c598a6280051263cc731c00288b266499200143d9732ccb000a1acd99a6680050c678cf33c00285344689a200141da5348d2000a0ad49a86a0005026b0d6358002803606c1b00013f5b3364d90009f4db1b66d8004f66e8dd37400279b7a6f1bc0013c1c0380e00009d8e19c2708004e8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_064 : Segment quarter 13 64 96 13024 :=
  Segment.checked 64 96 13024 (readColumns 32 0xc40011609600090c5f0004a6370002621f0001371120009e4940005084f80028d2a40014b164000a7cbb00054e620002ae3300015a9a8000af0db000586710002c93a4001679e0000b50f70005b47f0002df41000172214000ba1100005da8b0002f14700017aa44000be1280005f8968002ff4cc00181270000c153d00060ea100030a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_096 : Segment quarter 13 96 128 1534 :=
  Segment.checked 96 128 1534 (readColumns 32 0x4a87310024e3c8801251f8400911082004808b100238488801192604008a13e200440a7100214580801032e84007c98e20000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_128 : Segment quarter 13 128 160 8095 :=
  Segment.checked 128 160 8095 (readColumns 32 0x4700910023c04880120028400910162004900d10024c07880128044400950262004ac1510025a0c08012e0684009783a2004c02010026211880132098400998542004cc2d100268188801340d04009a8702004d43c10026a200801341104009a0902004cc4c10026628880132154400988b42004c05f10025e3208012d1a4400958dc200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_160 : Segment quarter 13 160 192 10000 :=
  Segment.checked 160 192 10000 (readColumns 32 0x200001329120009a8910004dc4c8002722800013a94e0009e0ae0004f45a00027c2ec0013e9800009f8c60004fe6600027e3440013e9ac0009f0db0004f6700002793900013b1d20009d0ed0004e07880026d3d4001349f2000990fd0004bc8080825841006128a100409290b0204808701023544408112a28040801170204008c810200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_192 : Segment quarter 13 192 224 986 :=
  Segment.checked 192 224 986 (readColumns 32 0x10000844310004582200023b150001238c20009406c0004b03b00025f)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_224 : Segment quarter 13 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_256 : Segment quarter 13 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_288 : Segment quarter 13 288 320 3567 :=
  Segment.checked 288 320 3567 (readColumns 32 0x2cc0013295c000998a90004ce518002672740013392e000998910004ca4500026220c0012f8f6000970730004b035000253180001268aa0009184900047c1d000233094001120000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_320 : Segment quarter 13 320 352 7694 :=
  Segment.checked 320 352 7694 (readColumns 32 0x40835100204188801020b84008085420040026100200118800ff0804007e83a2003f01a1001f60b8800f90504007c0242003d8101001e8070800f2030400780162003b40a1001d6050800e8028400728142003880a1001be050888dc0284626c81223b354091219a2040928ce0184a0650002553140012c982000974bd0004c05c000263)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_352 : Segment quarter 13 352 384 2439 :=
  Segment.checked 352 384 2439 (readColumns 32 0x6b14820037c971001cc468800eb210400778f82003c8751001ea370800f81a04007d0c42003f05c1001fc2b0800ff1444008009820040447100202218801020f840081074200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_384 : Segment quarter 13 384 416 2693 :=
  Segment.checked 384 416 2693 (readColumns 32 0x2f80015316a000a78ab00052c5080028d258001419140009e47d0004da37000261174001290920009002b00044e00000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_416 : Segment quarter 13 416 448 17268 :=
  Segment.checked 416 448 17268 (readColumns 32 0x5f8001862f4000c317500061ab880030d5b000186ace000c3163000616af00030a56400184aa8000c214f00060ca48003045100018127e000c01390005fc9a0002fb4b80017c250000bd5220005e48e0002ee45800175220000b990a0005c4818002dd3f00016c1ea000b4cee00059c738002c837c001611ae000af0cf00056a638002ae)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_448 : Segment quarter 13 448 480 21317 :=
  Segment.checked 448 480 21317 (readColumns 32 0x790f23c8002503c4789e2001295e03c0f0000956ef1de778004b076ced3b40025abb2761d80012e9d63aceb00097eea1d4750004c4744e83a000264b9e739ce001339cc398e60009a4e49c8720004d7718e338c0026db86709c200137dc0380e00009c6de9bc6f0004e66e8dd3740027536e6d9b60013b5b4368da0009e2d81b06c0004f46b4d63580027bb526a1a80013e5a634cd30009f8d11a2688004fe678cf33c00280b366699a00140d9732ccb000a0ac99926480050663cc731c002843166298a0014258630cc3000a14c11826080050b)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s013_480 : Segment quarter 13 480 512 17375 :=
  Segment.checked 480 512 17375 (readColumns 32 0x7f438113bfa1b087dfe0d0430ff06420f7f830100bfe170801ff0b0400ff8542007fc291003fc138801fe09c414ff04c2147f42610e3fa12888dfc090456fd8442327ec1f11cbf40c8901f900048efc00024e7dcfb3ec0022abec7d9f600116df43e8fa0008c4f99f27c8f83e0006697c8f93e47c1f000337be07c1f03e0f80019d5ef3dcf71ec7b000cf8f69ec7b0f63d8006827acf53d4002443d47a9ea001239e83d0f4000928f31e67980049a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row013 : Segment quarter 13 0 512 147105 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s013_000 s013_032) (Segment.join s013_064 s013_096)) (Segment.join (Segment.join s013_128 s013_160) (Segment.join s013_192 s013_224))) (Segment.join (Segment.join (Segment.join s013_256 s013_288) (Segment.join s013_320 s013_352)) (Segment.join (Segment.join s013_384 s013_416) (Segment.join s013_448 s013_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_000 : Segment quarter 14 0 32 20099 :=
  Segment.checked 0 32 20099 (readColumns 32 0x710e23880027338e719c6001389ca394e50009bce61cc730004d973ce739c0026aba4749d23a0e8001b41d43a8ea1d475000d96eb9d6758ea3a8006c7764ec3b0761d8003613b6769da3b0ec001af1de3bcef1dc77000d6ef01e0780f03c0006b2788f13c4781e0003563c8791e43c8f2001a99e63ccf31e479000d42f41e87a0f43d00069b7a8f53d47a1e80034abd67a9ea3d0f4001a3ded3d8f61ec7b000d12f79ee7b8f63d8006827c0f83e07c1f00033e3e47c9f23e0f81f07c0021d9f33e4f91f07c0f83e0010defa1f47d0fa3e87c1f0008697d4fa3e87d1f43e0f8004313ee7d9f63e8fa1f07c00216df83f0fc1f87e0fc3f0010aafc9f87e0fc3f07e1f85e1783e0f800c4e7e83809400223bf41d02e001101fb0e802000872fe074232)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_032 : Segment quarter 14 32 64 21060 :=
  Segment.checked 32 64 21060 (readColumns 32 0x51400185a94000c354f00061eaa000311564ac2b0002892ba5715c00144d622c4b1000a28b3966598005155acb52d40028b2e05c170001459742e8ba000a2cbc1785e0005165f4be2f80028ab026018000145585308c2000a28c498862000513634c6318002893226419000144195328ca000a1ecc9986600050d670ce33800285b40681a0001425a4348d2000a0cd39a6698005046acd535400280b5c6b9ae0013f9b1360d80009f6da9b46d0004f86e0dc3700027ab766e9ba0013c9be37cdf0009dce09c0700004ea)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_064 : Segment quarter 14 64 96 12789 :=
  Segment.checked 64 96 12789 (readColumns 32 0x840010f0840008e85700049a3400025c1dc001349080009d4900005004d8002892940014995c000a6cb7000546600002ab320001591a0000ae4d80005806f8002c6398001661da000b48f40005ae7d8002dd4040017120e000b990e0005d68a0002ef46800179a3e000bdd250005f4958002fe4c000180a6a000c113b00060ca0000309)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_096 : Segment quarter 14 96 128 1726 :=
  Segment.checked 96 128 1726 (readColumns 32 0x4b46f1002563a0801291e840093100200490861002424608011e2484008d132200458a01002225408010b2c4400821762003e8c810000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_128 : Segment quarter 14 128 160 8213 :=
  Segment.checked 128 160 8213 (readColumns 32 0x4700910023c04880120028400918162004940c10024e0688012903c400950222004b01310025a0b08012f060400980362004c41e100264108801330904009a04e2004d42b10026a170801360c84009b06a2004d83910026c1e8801361044009b08a2004d84910026a270801341484009a0ae2004cc5b10026230080130194400970d4200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_160 : Segment quarter 14 160 192 10059 :=
  Segment.checked 160 192 10059 (readColumns 32 0x1f40013190c0009a08e0004da4b0002712780013a14a0009dcac0004f45900027c2e40013f17e0009fcc40004fe6500027f33c0013f9aa0009f8da0004f86f80027b38c0013c9d00009d8ec0004e6780002703d4001361f200099cfc0004c48000025d4100512b20e03893d0a02048e8701023d44408118228040879160204008c810200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_192 : Segment quarter 14 192 224 899 :=
  Segment.checked 192 224 899 (readColumns 32 0x260004481e800236138001218b8000934680004aa3980025c)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_224 : Segment quarter 14 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_256 : Segment quarter 14 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_288 : Segment quarter 14 288 320 3672 :=
  Segment.checked 288 320 3672 (readColumns 32 0x2d00013195e000990aa0004cc5280026627c00133132000998930004ca46000263214001300fc000974760004b236800255190001278b20009244e000482200002370b80011581a000858000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_320 : Segment quarter 14 320 352 7581 :=
  Segment.checked 320 352 7581 (readColumns 32 0x400391002001a0801000c04008005a2003fc291001fc128800fd0884007e03e2003ec1c1001f40c8800f80584007b8282003d4111001e6078800f1034400778182003b40b1001d6050800e80284007281420038c0a1001c005084cdc0284506c8142343580911f1a4048918ce01c4986500a2523180012b184000968be0004bc5c800260)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_352 : Segment quarter 14 352 384 2231 :=
  Segment.checked 352 384 2231 (readColumns 32 0x350a31001ba4b0800e422c400749062003b47b1001e2398800f41b44007b0cc2003e0601001f42d8800fc1544007e8a02003f84b1001fe230801001044008007a200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_384 : Segment quarter 14 384 416 2816 :=
  Segment.checked 384 416 2816 (readColumns 32 0x30800154972000a88af000532528002912680014391e0009f4820004e43a0002661900012c0a40009203900046400000000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_416 : Segment quarter 14 416 448 17384 :=
  Segment.checked 416 448 17384 (readColumns 32 0x60000185af8000c3177000618b980030c5b8001862d2000c3165000616b000030b56c00184aac000c215100060ea600030551c00181a82000c053c0005fe9b0002fc4c40017ca56000bd9250005e68f8002ef46400176226000ba10c0005c6830002df3fc0016d1f0000b54f10005a0750002ca388001621b6000af8d3000570650002b1)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_448 : Segment quarter 14 448 480 21296 :=
  Segment.checked 448 480 21296 (readColumns 32 0x794f23c80024e3c6789e2001289e13c0f0000950ef9de778004ad770ee3b8002593b4769da0012e1d83b0ec00097aea9d4750004c274ce93a4002633a0741d000132dcd398e60009a0e51ca728004d4720e43900026c38a711c4001371c2384e10009c0df9be6f8004e46f0de378002743706e1b80013adb5368da0009ded91b26c8004f26b8d735c0027ab566a9aa0013e1a734cd30009f4d21a4690004fd680d03400027fb386719c00140598330cc000a06ca99465000505644c832000283b1a6318c00142188310c4000a12c21846100050a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s014_480 : Segment quarter 14 480 512 17281 :=
  Segment.checked 480 512 17281 (readColumns 32 0x7f4391153fa1b888dfe0d4436ff0662137f831104bfc178801ff0b4400ff8562007fc291003fc140801fe09c400ff04c20e7f42510bbfa12887dfc09044efe04422e7ec2011abf40e88f1f904c486fc00024a7dc00128bec000961f53e8fa0008bcfa1f47d0004657c8f93e400235be27c1f00011c9ef3dcf70008f0f71ee7b80047e7b0f63d800242bd47a9ea00122de93d0f4000922f39e679800497)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row014 : Segment quarter 14 0 512 147106 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s014_000 s014_032) (Segment.join s014_064 s014_096)) (Segment.join (Segment.join s014_128 s014_160) (Segment.join s014_192 s014_224))) (Segment.join (Segment.join (Segment.join s014_256 s014_288) (Segment.join s014_320 s014_352)) (Segment.join (Segment.join s014_384 s014_416) (Segment.join s014_448 s014_480))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_000 : Segment quarter 15 0 32 20190 :=
  Segment.checked 0 32 20190 (readColumns 32 0x70ce13840027438a711c4001391c8390e40009c0e59ca728004dc738e739c0026bba0741d000134dd33a4e91d074000d9cea9d4750ea3a8006c9760ec3b0761d8003623b4769da3b0ec001afddc3b8ee1dc77000d74ef9de778ee3b8006b5784f03c0781e000357bc6789e23c0f0001aa5e53c8f21e479000d48f39e6798f23c80069e7a4f43d07a1e80034c3d47a9ea3d0f4001a49ec3d8f61ec7b000d18f71ee7b8f63d8006867bcf73dc7b1ec0033fbe27c1f03e0f81f07c0021e5f23e4f91f07c0f83e0010e6fa1f47d0fa3e87c1f00086c7d4fa3e87d1f43e0f8004333ec7d9f63e8fa1f07c00217df73ecfb1f47d0f83e0010b0fc1f87e0fc3f07e1f83e0f800a517e51745ca62986e1b8360b4005253f41d03c00110dfb0ec11000878fd876235)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_032 : Segment quarter 15 32 64 21023 :=
  Segment.checked 32 64 21023 (readColumns 32 0x50c00185290000c354d00061ca9000310558001892b65695a00144d602c0b0000a28b2964590005155a4b42d00028b2dc5b96e001459722e4b9000a2cbb1765d8005165ecbd2f40028b2fe5f97e00145583304c1000a2ac39866180051462cc53140028931e6398e00144593324c9000a20cb9966580050e66ccd3340028633c6799e001429a2344d1000a10d29a4690005056a4d435000281b586b1ac001401b0360d80009fad99b26c8004fa6d8db36c0027bb726e1b80013d1bd378de0009e0e01c0700004ec)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_064 : Segment quarter 15 64 96 12519 :=
  Segment.checked 64 96 12519 (readColumns 32 0x6e0008c44f00048c310002561c4001320fe0009c08b0004f64b00028528400147954000a60b40005405e0002a83140015799a000adcd500057a6e0002c438c001651d4000b40f10005aa7c0002db3f80017020a000b950b0005d2888002ed45c0017923a000bd5220005f2940002fc4b400180266000c0d3800060a9e800308)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_096 : Segment quarter 15 96 128 1919 :=
  Segment.checked 96 128 1919 (readColumns 32 0x4c06b10025c3808012c1d8400950f62004a08110024a438801222344008f92820046c9a10022e510801122a840086164200414bd1001f66488000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_128 : Segment quarter 15 128 160 8329 :=
  Segment.checked 128 160 8329 (readColumns 32 0x4700810023c04880121024400918142004940b10024e06080129038400958202004b41210025c0a08013005c400988322004c81c1002660f8801340884009a84a2004d82810026e160801370bc4009c0662004e0361002701d0801380f84009c0842004e04610026e2508013713c4009b0a62004d4581002682e080133184400988cc200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_160 : Segment quarter 15 160 192 10108 :=
  Segment.checked 160 192 10108 (readColumns 32 0x1e4001309040009988b0004d64980027026c0013a1460009dcaa0004f45800027c2dc0013f17a0009fcc300050064000280338001401a60009fcd80004fc6e80027d3880013d9ce0009e0eb0004ec780002723d0001379f00009acfc0004cc7f80026140c0212da0e0309510a01c49a868102444400811ca260408ad1602042a8c810200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_192 : Segment quarter 15 192 224 827 :=
  Segment.checked 192 224 827 (readColumns 32 0x170004321b0002301200011f0ae000924640004a43780025a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_224 : Segment quarter 15 224 256 0 :=
  Segment.checked 224 256 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_256 : Segment quarter 15 256 288 0 :=
  Segment.checked 256 288 0 (readColumns 32 0x0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_288 : Segment quarter 15 288 320 3755 :=
  Segment.checked 288 320 3755 (readColumns 32 0x2d40013096000098cab0004c85300026528000133136000994940004c84700026321c00130900000978780004b43800025619c001288ba00092c520004882280023b0d80011803e000880000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_320 : Segment quarter 15 320 352 7457 :=
  Segment.checked 320 352 7457 (readColumns 32 0x3f83c1001fc1b8800fe0cc4007f05e2003f42b1001fa140800fc0904007d8422003e81e1001f20d8800f80604007b02a2003d0131001e6088800f103c4007781a2003b40c1001d4058800e80284007281420038c0a1001c0050800dd0284386c81422c3580a11c1a6048900cf0204906580e24e31c0412998600095cbf0004b65d00025e)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_352 : Segment quarter 15 352 384 2035 :=
  Segment.checked 352 384 2035 (readColumns 32 0x1a6508800dc250400719142003a0811001d83c8800ef1c8400790d62003d4651001ee2f8800f91644007d0a82003ec4f1001f8250800fd1144007f080200)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_384 : Segment quarter 15 384 416 2996 :=
  Segment.checked 384 416 2996 (readColumns 32 0x31400156178000a94b300053a5480029427c00145928000a04870004ee3d00026b1ac0012f0b400093c440004781100021f00000000000000000000000000000000000000000000000000000000000000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_416 : Segment quarter 15 416 448 17498 :=
  Segment.checked 416 448 17498 (readColumns 32 0x608001852fc000c2d79000618ba80030c5c0001862d8000c3167000616b100030b574001852b0000c215300060ea700030552400182288000c093e0005fe9c8002fd4cc0017d25a000bdd280005e8910002f147000176a2a000ba50f0005ca848002e14080016e1f6000b5cf40005a4768002cc398001639bc000b04d6000574670002b4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_448 : Segment quarter 15 448 480 21273 :=
  Segment.checked 448 480 21273 (readColumns 32 0x798f33cc0024cbc8791e400127de23c4f1000948f01e0780004aa774ee3b800257bb6769da0012d5d93b0ec000974eb1d6758004bf750ea3a8002623a2741d0001321ce39ce700099ae61cc730004d2724e43900026b38c719c6001369c3384e10009bce01c0700004e26f4de378002733746e9ba0013a5b736cdb0009dad99b26c8004f06c0d836000279b5a6b1ac0013d9a9350d40009f2d29a4690004fb688d13440027f33c6799e0014019a334cd000a04cb19665800504648c93240028331c6398e00141d8a314c5000a10c318661800509)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem s015_480 : Segment quarter 15 480 512 17205 :=
  Segment.checked 480 512 17205 (readColumns 32 0x7f03a1173fa1c889dfd0dc43eff0682177f8321073fc180801fe0b8400ff8562007fc2a1003fc140801fe09c400ff04c2067f8251093fa120869fd08c444fe04422a7ec21118bf40f08e1fa06447efc8082467e000126bee000951f50004b6fa0002617ccf93e4002343e47c9f20011b9f03e0f80008eaf79ee7b80047b7b4f63d800240bd67a9ea00121de93d0f400091af41e87a000493)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem row015 : Segment quarter 15 0 512 147134 :=
  (Segment.join (Segment.join (Segment.join (Segment.join s015_000 s015_032) (Segment.join s015_064 s015_096)) (Segment.join (Segment.join s015_128 s015_160) (Segment.join s015_192 s015_224))) (Segment.join (Segment.join (Segment.join s015_256 s015_288) (Segment.join s015_320 s015_352)) (Segment.join (Segment.join s015_384 s015_416) (Segment.join s015_448 s015_480))))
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

