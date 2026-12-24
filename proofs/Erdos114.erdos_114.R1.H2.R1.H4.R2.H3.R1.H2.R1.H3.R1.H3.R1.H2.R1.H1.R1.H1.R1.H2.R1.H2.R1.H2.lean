import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
# Counting positive samples of the quintic discriminant

I split the parameter box along phase or coefficient coordinates. Within
each subbox, I enclosed the sines by linear interpolation on the phase
grid and computed an integer lower polynomial for each signed column.
A run of samples is certified by checking the lower polynomial on the
entire band from the first sample to the last. The proof adds the
disjoint runs in every column, then transposes the count to give exactly
the sets of angular indices requested in the statement.

The integer interval library, sine table, Taylor estimates, interpolation
lemmas and sextic Bernstein test come from @bigdegenenergy's two proofs
below (Apache-2.0). I adapted the polynomial bound to allow independent
phase intervals and both signs of the height.
https://github.com/lefttosolve2/open-math-agents/blob/6a78196a58c079667349c41918b52ecdc99492a6/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1.lean
https://github.com/lefttosolve2/open-math-agents/blob/6a78196a58c079667349c41918b52ecdc99492a6/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H4.R1.H3.lean
-/
noncomputable section
open Set MeasureTheory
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
end EHP.Certificates.QuinticPaired
open Set
namespace EHP.Certificates

/-- Integer coefficients of the height polynomial. Its fifth coefficient
vanishes identically. -/
structure HeightSextic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  g : ℤ

namespace HeightSextic

def value {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.a + t*(p.b + t*(p.c + t*(p.d + t*(p.e + t^2*p.g))))

def first {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.b + t*(2*p.c + t*(3*p.d + t*(4*p.e + 6*t^2*p.g)))

def second {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  2*p.c + t*(6*p.d + t*(12*p.e + 30*t^2*p.g))

def third {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  6*p.d + t*(24*p.e + 120*t^2*p.g)

/-- The seven Bernstein coefficients on [l,u], multiplied by 120. The
last three are evaluated at the right endpoint. -/
structure Controls (R : Type*) where
  b₀ : R
  b₁ : R
  b₂ : R
  b₃ : R
  b₄ : R
  b₅ : R
  b₆ : R

def controls {R : Type*} [Ring R] (p : HeightSextic) (l u : R) : Controls R :=
  let w := u-l
  let L := 120*p.value l
  let U := 120*p.value u
  let dL := w*p.first l
  let dU := w*p.first u
  let sL := w^2*p.second l
  let sU := w^2*p.second u
  ⟨L, L+20*dL, L+40*dL+4*sL, L+60*dL+12*sL+w^3*p.third l,
    U-40*dU+4*sU, U-20*dU, U⟩

def Controls.Positive {R : Type*} [Zero R] [LT R] (B : Controls R) : Prop :=
  0<B.b₀ ∧ 0<B.b₁ ∧ 0<B.b₂ ∧ 0<B.b₃ ∧ 0<B.b₄ ∧ 0<B.b₅ ∧ 0<B.b₆

instance {R : Type*} [Zero R] [LT R] [DecidableLT R] (B : Controls R) : Decidable B.Positive :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def positive (p : HeightSextic) (w : QuinticPaired.Band) : Bool :=
  decide ((p.controls (w.lo:ℤ) w.hi).Positive)

set_option maxHeartbeats 6000000 in
private theorem expansion (p : HeightSextic) (l u x : ℝ) :
    let B := p.controls l u
    120*(u-l)^6*p.value x =
      B.b₀*(u-x)^6 + 6*B.b₁*(u-x)^5*(x-l) + 15*B.b₂*(u-x)^4*(x-l)^2 +
      20*B.b₃*(u-x)^3*(x-l)^3 + 15*B.b₄*(u-x)^2*(x-l)^4 +
      6*B.b₅*(u-x)*(x-l)^5 + B.b₆*(x-l)^6 := by
  dsimp only [controls,value,first,second,third]
  push_cast
  ring

theorem positive_sound {p : HeightSextic} {w : QuinticPaired.Band}
    (hw : w.lo<w.hi) (hc : p.positive w=true) {x : ℝ}
    (hx : x ∈ Icc (w.lo:ℝ) w.hi) : 0 < p.value x := by
  have hz : (p.controls (w.lo:ℤ) w.hi).Positive := of_decide_eq_true hc
  have hr : (p.controls (w.lo:ℝ) w.hi).Positive := by
    dsimp only [Controls.Positive,controls,value,first,second,third] at hz ⊢
    exact_mod_cast hz
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hr
  have hL := sub_nonneg.mpr hx.1
  have hU := sub_nonneg.mpr hx.2
  have hwidth : (w.lo:ℝ)<w.hi := by exact_mod_cast hw
  have H := expansion p (w.lo:ℝ) w.hi x
  dsimp only at H
  have pos : 0 < 120*((w.hi:ℝ)-w.lo)^6*p.value x := by
    rw [H]
    rcases lt_or_ge x (w.hi:ℝ) with h|h
    · have hU' := sub_pos.mpr h
      positivity
    · have hL' := sub_pos.mpr (hwidth.trans_le h)
      positivity
  exact pos_of_mul_pos_right pos (by positivity)

end HeightSextic
end EHP.Certificates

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

def HasSecondBounds (f : ℝ → ℝ) (A B C : ℝ) : Prop :=
  ∃ f₁ f₂ : ℝ → ℝ,
    (∀ x, HasDerivAt f (f₁ x) x) ∧ (∀ x, HasDerivAt f₁ (f₂ x) x) ∧
    ∀ x, |f x|  ≤  A ∧ |f₁ x|  ≤  B ∧ |f₂ x|  ≤  C

theorem HasSecondBounds.nonneg {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) : 0  ≤  A ∧ 0  ≤  B ∧ 0  ≤  C := by
  obtain ⟨f₁, f₂, _, _, hb⟩ := hf
  exact ⟨(abs_nonneg _).trans (hb 0).1,
    (abs_nonneg _).trans (hb 0).2.1, (abs_nonneg _).trans (hb 0).2.2⟩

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

theorem HasSecondBounds.interpolation {f : ℝ → ℝ} {A B C : ℝ}
    (hf : HasSecondBounds f A B C) (a b t : ℝ) (hab : a  ≤  b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * f a + t * f b - C * (b - a) ^ 2 / 8  ≤  f ((1 - t) * a + t * b) := by
  have hC := hf.nonneg.2.2
  obtain ⟨f₁, f₂, h₁, h₂, hb⟩ := hf
  exact interpolation_lower_bound f f₁ f₂ a b C t hab hC ht
    (continuous_iff_continuousAt.mpr (fun x => (h₁ x).continuousAt)).continuousOn
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (fun x _ => (le_abs_self _).trans (hb x).2.2)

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

end EHP
end
end
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

/-- Linear interpolation loses at most (b-a)^2/8 in sine.
In the grid units used here this is bounded by 5d^2/16. -/
def loss (l u : ℕ) : ℤ := ((5 * (u-l)^2 + 15) / 16 : ℕ)
def arc (l u : ℕ) : IntSpan :=
  let a := span quarter l
  let b := span quarter u
  ⟨min a.lo b.lo - loss l u, max a.hi b.hi + loss l u⟩

theorem loss_le {l u : ℕ} (h : l ≤ u) :
    65536 * ((angle u - angle l) ^ 2 / 8) ≤ (loss l u : ℝ) := by
  have hd : angle u - angle l = ((u-l:ℕ):ℝ) * Real.pi / 512 := by
    unfold angle
    rw [Nat.cast_sub h]
    ring
  have a : 5*(u-l)^2 ≤ 16*((5*(u-l)^2+15)/16) := by omega
  have b : 5*((u-l:ℕ):ℝ)^2 ≤ 16*(loss l u : ℝ) := by
    unfold loss
    exact_mod_cast a
  have hp : Real.pi ^ 2 ≤ 10 := by
    have hp' := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2
    norm_num at hp'
    linarith
  rw [hd]
  linarith only [b, mul_le_mul_of_nonneg_left hp (sq_nonneg ((u-l:ℕ):ℝ))]

theorem arc_mem {l u : ℕ} {x : ℝ} (hx : x ∈ Icc (angle l) (angle u)) :
    (arc l u).Contains (65536 * Real.sin x) := by
  have hab := hx.1.trans hx.2
  have h : l ≤ u := by
    have hcast : (l:ℝ) ≤ u := by
      unfold angle at hab
      exact le_of_mul_le_mul_right (by linarith only [hab] : (l:ℝ)*Real.pi ≤ u*Real.pi) Real.pi_pos
    exact_mod_cast hcast
  have L := sin_mem quarter quarter_valid l
  have U := sin_mem quarter quarter_valid u
  have hsin : HasSecondBounds Real.sin 1 1 1 := by
    simpa using hasSecondBounds_sin_affine 1 0
  have hneg : HasSecondBounds (fun t => -Real.sin t) 1 1 1 := by
    simpa using hasSecondBounds_sin_affine (-1) 0
  have lower (f : ℝ → ℝ) (hf : HasSecondBounds f 1 1 1) (m : ℝ)
      (ha : m ≤ 65536 * f (angle l)) (hb : m ≤ 65536 * f (angle u)) :
      m - (loss l u : ℝ) ≤ 65536 * f x := by
    have e := interval_lower_bound_from_interpolation f (angle l) (angle u)
      (1 * (angle u - angle l)^2/8) (m / 65536) hab (by positivity)
      (fun t ht => hf.interpolation _ _ t hab ht)
      (by linarith only [ha]) (by linarith only [hb]) x hx
    linarith only [e,loss_le h]
  let a := span quarter l
  let b := span quarter u
  have low := lower Real.sin hsin (min (a.lo:ℝ) (b.lo:ℝ))
      ((min_le_left ..).trans L.1) ((min_le_right ..).trans U.1)
  have high := lower (fun t => -Real.sin t) hneg (-(max (a.hi:ℝ) (b.hi:ℝ)))
    (by rw [mul_neg]; exact neg_le_neg (L.2.trans (le_max_left ..)))
    (by rw [mul_neg]; exact neg_le_neg (U.2.trans (le_max_right ..)))
  change ((min a.lo b.lo - loss l u:ℤ):ℝ) ≤ _ ∧ _ ≤ ((max a.hi b.hi + loss l u:ℤ):ℝ)
  push_cast
  exact ⟨low, by linarith only [high]⟩

end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

/-- J, S, and K have scale 65536². The remaining factors have scale 65536. -/
def poly (Y X J S K R : IntSpan) : HeightSextic :=
  let M : ℤ := 65536
  let a := 27*M^3*(R.mul Y).square.lo + 4*(Y.mul (J.mul J.square)).lo
  let b := 54*M^3*((R.mul Y).mul S).lo
  let c := 27*M^3*S.square.lo-36*M^3*J.square.hi
  let d := 108*M^5*(R.mul X).lo
  let e := 108*M^5*K.lo
  ⟨a*512^6,b*512^5,c*512^4,d*512^3,e*512^2,-108*M^7⟩

noncomputable def value (y x j s k r h : ℝ) : ℝ :=
  (r*y)^2 + 4/27*y*j^3 + h^2*(s^2-4/3*j^2) + 4*k*h^4 - 4*h^6 +
    r*(2*h*y*s+4*h^3*x)

set_option maxHeartbeats 2000000 in
theorem poly_lower {Y X J S K R : IntSpan} {y x j s k r h : ℝ}
    (hy : Y.Contains (65536*y)) (hx : X.Contains (65536*x))
    (hj : J.Contains (65536^2*j)) (hs : S.Contains (65536^2*s))
    (hk : K.Contains (65536^2*k)) (hr : R.Contains (65536*r)) (hh : 0 ≤ h) :
    (poly Y X J S K R).value (512*h) ≤
      512^6*(27*65536^7)*value y x j s k r h := by
  let A : ℤ := 27*65536^3*(R.mul Y).square.lo + 4*(Y.mul (J.mul J.square)).lo
  let B : ℤ := 54*65536^3*((R.mul Y).mul S).lo
  let C : ℤ := 27*65536^3*S.square.lo-36*65536^3*J.square.hi
  let D : ℤ := 108*65536^5*(R.mul X).lo
  let E : ℤ := 108*65536^5*K.lo
  have ha : (A:ℝ) ≤ 27*65536^7*((r*y)^2+4/27*y*j^3) := by
    dsimp only [A]; push_cast
    linarith only [(IntSpan.square_mem (IntSpan.mul_mem hr hy)).1,
      (IntSpan.mul_mem hy (IntSpan.mul_mem hj (IntSpan.square_mem hj))).1]
  have hb : (B:ℝ) ≤ 27*65536^7*(2*r*y*s) := by
    dsimp only [B]; push_cast
    linarith only [(IntSpan.mul_mem (IntSpan.mul_mem hr hy) hs).1]
  have hc : (C:ℝ) ≤ 27*65536^7*(s^2-4/3*j^2) := by
    dsimp only [C]; push_cast
    linarith only [(IntSpan.square_mem hs).1,(IntSpan.square_mem hj).2]
  have hd : (D:ℝ) ≤ 27*65536^7*(4*r*x) := by
    dsimp only [D]; push_cast
    linarith only [(IntSpan.mul_mem hr hx).1]
  have he : (E:ℝ) ≤ 27*65536^7*(4*k) := by
    dsimp only [E]; push_cast
    linarith only [hk.1]
  change (HeightSextic.mk (A*512^6) (B*512^5) (C*512^4) (D*512^3)
    (E*512^2) (-108*65536^7)).value _ ≤ _
  dsimp only [HeightSextic.value,value]
  push_cast
  linarith only [ha, mul_le_mul_of_nonneg_right hb hh,
    mul_le_mul_of_nonneg_right hc (sq_nonneg h),
    mul_le_mul_of_nonneg_right hd (pow_nonneg hh 3),
    mul_le_mul_of_nonneg_right he (pow_nonneg hh 4)]

structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  lo : ℕ
  hi : ℕ

def Box.has (B : Box) (α β f : ℝ) : Prop :=
  α ∈ Icc (angle B.a) (angle B.b) ∧ β ∈ Icc (angle B.c) (angle B.d) ∧
  f ∈ Icc (B.lo/65536 : ℝ) (B.hi/65536 : ℝ)

def sextic (B : Box) (i : ℕ) (pos : Bool) : HeightSextic :=
  let n := 2*i + 1
  let F : IntSpan := ⟨B.lo,B.hi⟩
  let R := arc (2*n + B.a + B.c) (2*n + B.b + B.d)
  let Y := arc (5*n + B.a) (5*n + B.b)
  let X := arc (5*n + B.a + 256) (5*n + B.b + 256)
  let J := F.mul (arc (3*n + B.a) (3*n + B.b))
  let S := F.mul (span quarter (2*n))
  let K := F.mul (span quarter (2*n+256))
  poly Y X J S K (bif pos then R else R.neg)

noncomputable def test (α β f θ h : ℝ) : ℝ :=
  Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
  4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
  2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
  h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
  4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) + 4*h^4*f*Real.cos (2*θ)-4*h^6

theorem times_mem {F I : IntSpan} {f x : ℝ} (hf : F.Contains (65536*f))
    (hx : I.Contains (65536*x)) : (F.mul I).Contains (65536^2*(f*x)) := by
  rw [show (65536:ℝ)^2*(f*x) = (65536*f)*(65536*x) by ring]
  exact IntSpan.mul_mem hf hx

set_option maxHeartbeats 2500000 in
theorem column_bound {B : Box} {α β f : ℝ} (hB : B.has α β f) (i : ℕ) (pos : Bool)
    (h : ℝ) (hh : 0 ≤ h) :
    (sextic B i pos).value (512*h) ≤ 512^6*(27*65536^7)*
      test α β f (angle (2*i+1)) (bif pos then h else -h) := by
  let n := 2*i+1
  let θ := angle n
  let F : IntSpan := ⟨B.lo,B.hi⟩
  obtain ⟨ha,hb,hf⟩ := hB
  have hf' : F.Contains (65536*f) := by
    simp only [F,IntSpan.Contains,Int.cast_natCast]
    constructor <;> linarith only [hf.1,hf.2]
  have mul_angle (m : ℕ) : angle (m*n) = m*θ := by
    unfold θ angle
    push_cast
    ring
  have add_angle (m l : ℕ) : angle (m+l) = angle m + angle l := by
    unfold angle; push_cast; ring
  have ht : angle 256 = Real.pi / 2 := by norm_num [angle]; ring
  have H (m : ℕ) : (arc (m*n+B.a) (m*n+B.b)).Contains
      (65536*Real.sin (m*θ+α)) := by
    apply arc_mem
    rw [add_angle, add_angle (m*n) B.b, mul_angle]
    exact ⟨by gcongr; exact ha.1, by gcongr; exact ha.2⟩
  have hY := H 5
  have hJ := times_mem hf' (H 3)
  have hX : (arc (5*n+B.a+256) (5*n+B.b+256)).Contains
      (65536*Real.cos (5*θ+α)) := by
    rw [← Real.sin_add_pi_div_two]
    apply arc_mem
    simp only [add_angle, mul_angle, ht, Nat.cast_ofNat]
    constructor <;> linarith only [ha.1,ha.2]
  have hR : (arc (2*n+B.a+B.c) (2*n+B.b+B.d)).Contains
      (65536*Real.sin (2*θ+α+β)) := by
    apply arc_mem
    simp only [add_angle,mul_angle,Nat.cast_ofNat]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  have hS := times_mem hf' (sin_mem quarter quarter_valid (2*n))
  have hK := times_mem hf' (cos_mem quarter quarter_valid (2*n))
  simp only [mul_angle, Nat.cast_ofNat] at hS hK hY hJ
  cases pos
  · have neg : (arc (2*n+B.a+B.c) (2*n+B.b+B.d)).neg.Contains
        (65536*(-Real.sin (2*θ+α+β))) := by rw [mul_neg]; exact IntSpan.neg_mem hR
    refine (poly_lower hY hX hJ hS hK neg hh).trans_eq ?_
    change _ = 512^6*(27*65536^7)*test α β f θ (-h)
    unfold value test
    ring
  · refine (poly_lower hY hX hJ hS hK hR hh).trans_eq ?_
    change _ = 512^6*(27*65536^7)*test α β f θ h
    unfold value test
    ring
end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open QuinticPaired QuinticSineGrid Set

noncomputable def height (j : ℕ) : ℝ := (2*(j:ℝ)+1-448)*(1/256)
def good (α β f : ℝ) (i j : ℕ) : Prop := 0 < test α β f (angle (2*i+1)) (height j)
noncomputable instance (α β f : ℝ) (i j : ℕ) : Decidable (good α β f i j) :=
  inferInstanceAs (Decidable (0 < test α β f (angle (2*i+1)) (height j)))

/-- Bands store indices in the height grid, upper endpoint excluded. -/
def ticks (w : Band) (pos : Bool) : Band :=
  bif pos then ⟨4*(w.lo-224)+2, 4*(w.hi-224)-2⟩
  else ⟨4*(224-w.hi)+2, 4*(224-w.lo)-2⟩
def valid (B : Box) (i : ℕ) (w : Band) : Bool :=
  decide (w.lo+1 < w.hi ∧ w.hi ≤ 448 ∧ (w.hi ≤ 224 ∨ 224 ≤ w.lo)) &&
    (sextic B i (224 ≤ w.lo)).positive (ticks w (224 ≤ w.lo))

theorem valid_good {B : Box} {i j : ℕ} {w : Band} (h : valid B i w = true)
    {α β f : ℝ} (hB : B.has α β f) (hj : j ∈ Finset.Ico w.lo w.hi) : good α β f i j := by
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hu,hb,hs⟩ := of_decide_eq_true h0
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
  have aux (pos : Bool) (x : ℝ) (hx : 0 ≤ x) (e : (bif pos then x else -x) = height j)
      (hv : (sextic B i pos).positive (ticks w pos) = true)
      (ht : (ticks w pos).lo < (ticks w pos).hi)
      (hm : 512*x ∈ Icc ((ticks w pos).lo:ℝ) (ticks w pos).hi) : good α β f i j := by
    have z := (HeightSextic.positive_sound ht hv hm).trans_le (column_bound hB i pos x hx)
    rw [e] at z
    exact pos_of_mul_pos_right z (by norm_num)
  rcases hs with hs|hs
  · have neg : ¬ 224 ≤ w.lo := by omega
    simp only [decide_eq_false neg] at h1
    have hh : 0 ≤ -height j := by
      unfold height
      linarith only [show (j:ℝ) ≤ 223 by exact_mod_cast (show j ≤ 223 by omega)]
    refine aux false (-height j) hh (by simp) h1 (by simp [ticks]; omega) ?_
    have hhi : 2 ≤ 4*(224-w.lo) := by omega
    change 512 * -height j ∈ Icc ((↑(4*(224-w.hi)+2:ℕ)):ℝ) ((↑(4*(224-w.lo)-2:ℕ)):ℝ)
    unfold height
    rw [Nat.cast_sub hhi]
    push_cast [Nat.cast_sub hs, Nat.cast_sub (show w.lo ≤ 224 by omega)]
    constructor <;> linarith only [show (w.lo:ℝ) ≤ j by exact_mod_cast hl,
      show (j:ℝ)+1 ≤ w.hi by exact_mod_cast hr]
  · simp only [decide_eq_true hs] at h1
    have hh : 0 ≤ height j := by
      unfold height
      linarith only [show (224:ℝ) ≤ j by exact_mod_cast (hs.trans hl)]
    refine aux true (height j) hh rfl h1 (by simp [ticks]; omega) ?_
    have hhi : 2 ≤ 4*(w.hi-224) := by omega
    change 512 * height j ∈ Icc ((↑(4*(w.lo-224)+2:ℕ)):ℝ) ((↑(4*(w.hi-224)-2:ℕ)):ℝ)
    unfold height
    rw [Nat.cast_sub hhi]
    push_cast [Nat.cast_sub hs, Nat.cast_sub (show 224 ≤ w.hi by omega)]
    constructor <;> linarith only [show (w.lo:ℝ) ≤ j by exact_mod_cast hl,
      show (j:ℝ)+1 ≤ w.hi by exact_mod_cast hr]

def bandsOK (B : Box) (i : ℕ) : List Band → ℕ → Bool
  | [], _ => true
  | w :: ws, m => decide (m ≤ w.lo) && valid B i w && bandsOK B i ws w.hi

def size : List Band → ℕ
  | [] => 0
  | w :: ws => w.hi-w.lo + size ws

theorem sizes {B : Box} (i : ℕ) {α β f : ℝ} (hB : B.has α β f)
    (ws : List Band) (m : ℕ) (h : bandsOK B i ws m = true) :
    size ws ≤ ((Finset.Ico m 448).filter (good α β f i)).card := by
  induction ws generalizing m with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    simp only [bandsOK,Bool.and_eq_true,decide_eq_true_eq] at h
    have hv := h.1.2
    have bound := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1).2.1
    let L := Finset.Ico w.lo w.hi
    let R := (Finset.Ico w.hi 448).filter (good α β f i)
    have dis : Disjoint L R := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact (Finset.mem_Ico.mp hx).2.not_ge (Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1).1
    have sub : L ∪ R ⊆ (Finset.Ico m 448).filter (good α β f i) := by
      intro j hj
      rcases Finset.mem_union.mp hj with hl|hr
      · obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp hl
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h.1.1.trans h0,h1.trans_le bound⟩,
          valid_good hv hB hl⟩
      · obtain ⟨hj,goodj⟩ := Finset.mem_filter.mp hr
        obtain ⟨h0,h1⟩ := Finset.mem_Ico.mp hj
        have ha := (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by have := h.1.1; omega,h1⟩,goodj⟩
    have card : L.card = w.hi-w.lo := Nat.card_Ico _ _
    rw [size,← card]
    exact (Nat.add_le_add_left (ih w.hi h.2) _).trans
      ((Finset.card_union_of_disjoint dis).symm.le.trans (Finset.card_le_card sub))

def blockOK (B : Box) : List (List Band) → ℕ → Bool
  | [], _ => true
  | ws :: rest, i => bandsOK B i ws 0 && blockOK B rest (i+1)

def total : List (List Band) → ℕ
  | [] => 0
  | ws :: rest => size ws + total rest

noncomputable def count (α β f : ℝ) (i : ℕ) : ℕ :=
  ((Finset.range 448).filter (good α β f i)).card

def Segment (B : Box) (i j u : ℕ) : Prop :=
  ∀ α β f, B.has α β f → u ≤ ∑ k ∈ Finset.Ico i j, count α β f k

theorem Segment.checked {B : Box} {i j u : ℕ} (cols : List (List Band))
    (ok : blockOK B cols i = true) (stop : i+cols.length = j) (units : total cols = u) :
    Segment B i j u := by
  subst j u
  intro α β f hB
  induction cols generalizing i with
  | nil => simp [total]
  | cons ws cols ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
    have c := sizes i hB ws 0 ha
    rw [Nat.Ico_zero_eq_range] at c
    rw [total,List.length_cons, show i + (cols.length+1) = i+1+cols.length by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show i < i+1+cols.length by omega)]
    exact Nat.add_le_add c (ih hb)

theorem Segment.join {B : Box} {i j k u v : ℕ} (a : Segment B i j u) (b : Segment B j k v)
    (h : i ≤ j) (e : j ≤ k) : Segment B i k (u+v) := by
  intro α β f hf
  rw [← Finset.sum_Ico_consecutive _ h e]
  exact Nat.add_le_add (a _ _ _ hf) (b _ _ _ hf)
end EHP.Certificates.Pixel
namespace EHP.Certificates.Pixel
open Set QuinticPaired QuinticSineGrid

/-- Little-endian nine-bit band endpoints and a four-bit count per column. -/
def readBands : ℕ → ℕ → List Band :=
  Nat.rec (motive := fun _ => ℕ → List Band) (fun _ => [])
    (fun _ more n =>
      ⟨Nat.land n 511, Nat.land (Nat.shiftRight n 9) 511⟩ :: more (Nat.shiftRight n 18))

def readColumns : ℕ → ℕ → List (List Band) :=
  Nat.rec (motive := fun _ => ℕ → List (List Band)) (fun _ => [])
    (fun _ more n =>
      let len := Nat.land n 15
      let tail := Nat.shiftRight n 4
      readBands len tail :: more (Nat.shiftRight tail (Nat.mul len 18)))

def Covered (B : Box) : Prop :=
  ∀ α β f, B.has α β f → 25992 ≤ ∑ i ∈ Finset.range 256, count α β f i

theorem finish {B : Box} {u : ℕ} (h : Segment B 0 256 u) (hu : 25992 ≤ u) : Covered B := by
  intro α β f hf
  rw [Finset.range_eq_Ico]
  exact hu.trans (h _ _ _ hf)

theorem cutA {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,m,c,d,e,g⟩) (r : Covered ⟨m,b,c,d,e,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total α (angle m) with h|h
  · exact l α β f ⟨⟨ha.1,h⟩,hb,hf⟩
  · exact r α β f ⟨⟨h,ha.2⟩,hb,hf⟩

theorem cutB {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,b,c,m,e,g⟩) (r : Covered ⟨a,b,m,d,e,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total β (angle m) with h|h
  · exact l α β f ⟨ha,⟨hb.1,h⟩,hf⟩
  · exact r α β f ⟨ha,⟨h,hb.2⟩,hf⟩

theorem cutF {a b c d e g : ℕ} (m : ℕ)
    (l : Covered ⟨a,b,c,d,e,m⟩) (r : Covered ⟨a,b,c,d,m,g⟩) :
    Covered ⟨a,b,c,d,e,g⟩ := by
  rintro α β f ⟨ha,hb,hf⟩
  rcases le_total f ((m:ℝ)/65536) with h|h
  · exact l α β f ⟨ha,hb,⟨hf.1,h⟩⟩
  · exact r α β f ⟨ha,hb,⟨h,hf.2⟩⟩

theorem transpose {B : Box} (h : Covered B) {α β f : ℝ} (hf : B.has α β f) :
    ∃ s : ℕ → Finset ℕ, (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j, 0 < test α β f ((2*(i:ℝ)+1)*(Real.pi/512)) (height j)) ∧
        25992 ≤ ∑ j ∈ Finset.range 448, (s j).card := by
  let cells (j : ℕ) := (Finset.range 256).filter fun i => good α β f i j
  refine ⟨cells, fun j _ => Finset.filter_subset .., ?_, ?_⟩
  · intro j _ i hi
    have g := (Finset.mem_filter.mp hi).2
    rw [show (2*(i:ℝ)+1)*(Real.pi/512) = angle (2*i+1) by unfold angle; push_cast; ring]
    exact g
  · refine (h α β f hf).trans_eq ?_
    simp only [count,cells,Finset.card_filter]
    exact Finset.sum_comm
end EHP.Certificates.Pixel

namespace EHP.Certificates.Pixel
def b0 : Box := ⟨16,24,192,208,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 64 9432 :=
  Segment.checked (readColumns 64 0x19484164a08592811641fc58e7e1631f458a7c1619ec5827a15f1e45767815c1dc568771581d855876174b81c0dc521dcdeae070359387837eb81c0d34a1ece08e0703411480385381c0ce288381c0cb28ab81c0c928db81c0c7290381c0c4292b81c0c2295381c0bf297b81c0bd29a381c0ba29cb81c0b729eb81c0b42a1381c0b22a3b81c0af2a5b81c0ac2a7b81c0a82aa381c0a52ac381c0a22ae381c0a02b0381c09d2b1b81c09a2b3b81c0982b5381c0972b6b81c0972b8381c0962b9b81c0972bb381c0972bc381c0982bdb81c0982beb81c0992c0381c09b2c1381c09c2c2381c09e2c3381c0a02c3b81c0a22c4b81c0a42c5381c0a72c6381c0aa2c6b81c0ad2c7381c0b02c7b81c0b42c8381c0b82c8381c0bc2c8b81c0c12c8b81c0c62c8b81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c64 : Segment b0 64 128 3846 :=
  Segment.checked (readColumns 64 0x89381c0af288381c0ae287381c0ad285b81c0ad284b81c0ad283381c0ad282381c0ad280b81c0ad27f381c0ad27db81c0ad27cb81c0ae27b381c0ae279b81c0af278381c0b0276b81c0b1275381c0b2273b81c0b4272381c0b62702e05b8bb16bafc40000001d6e0703749eae07036c9f8e070364a06e070360a10e070360a1ae07035ca22e07035ca2ae07035ca32e07035ca38e07035ca3ee07035ca44e070360a4ae070364a4ee070364a52e070368a56e07036ca5ae07036ca5ce070370a5ee070374a60e070378a62e0198b80662e219839865eec196bcd70a1294bed7c9c291c198498262a5058e9216423c5928d164a2c5948916521c594851) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 192 5700 :=
  Segment.checked (readColumns 64 0x5c2505848d1652245a08516b20c5b8811701fc5c6e0701f89cce0701f09d2e0701f09d6e0701ec9dce0701ec9e0e0701ec9e4e0701ec9eae0701f09eee0701f49f0e0701f89f4e0701fc9f8e0702009fae0702089fce0702109fee070218a00e070220a02e070228a02e070234a02e070240a02e070248a02e070258a00e0702649fce0702749f8e0702849f4e0702949eee0702a49e8e0702b89e0e0702d09dae0702e89d2e0703049cce070324a390571381c0d438fbe8640f219039c640e0190b81c0dc290b81c0d9290b81c0d5290b81c0d2290b81c0cf290b81c0cc290381c0c9290381c0c6290381c0c428fb81c0c128fb81c0bf28f381c0bd28eb81c0bb28e381c0b928d381c0b728cb81c0b628c381c0b428b381c0b328ab81c0b1289b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c192 : Segment b0 192 256 7974 :=
  Segment.checked (readColumns 64 0x1dae0700b89c6e06d8b89c02f175381c02f278b81c03027b381c03027d381c03127f381c032281381c033282381c034283b81c035284b81c037285b81c038286b81c03a287381c03c287b81c03e287b81c040288381c042288381c044288381c046287b81c049287b81c04b287381c04e286b81c051286381c054285b81c057285381c05a284b81c05e284381c061283381c065282b81c06a282381c06e281b81c073281381c078280b81c07d280381c082280381c08827fb81c08d27fb81c09227f381c09827f381c09d27f381c0a127eb81c0a627eb81c0aa27eb81c0ae27e381c0b227db81c0b627d381c0ba27cb81c0bf27bb81c0c327a381c0c8277b81c0ce273b81c0d7200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join (Segment.join b0c0 b0c64 (by decide) (by decide)) (Segment.join b0c128 b0c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b1 : Box := ⟨16,24,208,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 64 8833 :=
  Segment.checked (readColumns 64 0x5ca445748f15d2345748c15ca285728815c21c56c8615aa145668415820c55a8215520454e81151a005d2e070371348337a381c0d627e381c0d2281381c0d0284381c0cd287381c0cb289b81c0c928c381c0c728f381c0c5291b81c0c3294381c0c1296b81c0be298b81c0bc29b381c0ba29db81c0b72a0381c0b52a2381c0b22a4b81c0b02a7381c0ad2a9381c0aa2ab381c0a72ad381c0a52af381c0a22b1381c0a02b3381c09d2b4b81c09c2b6381c09b2b7b81c09a2b9381c09a2bab81c09a2bc381c09b2bd381c09b2beb81c09c2bfb81c09d2c0b81c09e2c1b81c0a02c2b81c0a12c3b81c0a32c4b81c0a52c5381c0a82c6381c0aa2c6b81c0ad2c7381c0b02c7b81c0b42c8381c0b82c8b81c0bc2c8b81c0c12c9381c0c62c9381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c64 : Segment b1 64 128 4008 :=
  Segment.checked (readColumns 64 0x226e0702b4a24e0702b0a20e0702aca1ce0702aca16e0702a8a12e0702a8a0ee0702a4a08e0702a4a02e0702a49fee0702a49f8e0702a49f2e0702a89eee0702a89e8e0702ac9e2e0702ac9dce0702b09d6e0702b49d0e0702b89cae0702c09c4e0702c49beb316dad85aaba163b1440001d6e0703789ece07036c9fae070364a08e070360a12e07035ca1ce070358a26e070354a2ee070354a36e070350a3ce070350a44e070350a4ae070350a50e070354a54e070354a58e070358a5ce07035ca60e07035ca64e070360a66e070364a6ae070368a6ae07036ca6ce070370a6ce070374a6ee019b38066ce519a3a8664ef197bd8654fe19142c554a7159a7456c9915c258572931) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 192 5229 :=
  Segment.checked (readColumns 64 0x5c260584911652305a28916ba185b8841702085c6e0702049cce0702009d0e0702009d6e0701fc9dae0701fc9dee0701fc9e2e0702009e6e0702049eae0702089ece07020c9f0e0702149f2e0702189f4e0702209f6e0702289f8e0702309f8e07023c9f8e0702449f8e0702509f8e07025c9f6e07026c9f4e0702789f0e0702889ece0702989e8e0702a89e4e0702bc9dee0702d49d8e0702e89d2e0703049cae070324a2b0971381c0d438dbf0638f418eba463ae118f381c0dd28f381c0da28f381c0d628fb81c0d328fb81c0d028fb81c0cd28fb81c0ca28fb81c0c828f381c0c528f381c0c228f381c0c028eb81c0bd28e381c0bb28e381c0b928db81c0b728d381c0b528cb81c0b328c381c0b228b381c0b028ab81c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c192 : Segment b1 192 256 8178 :=
  Segment.checked (readColumns 64 0x1dae0700b89c6e06d8b89c02e175381c02e278b81c02f27bb81c02f27db81c03027fb81c031281b81c032283381c033284b81c034285b81c035286b81c037287b81c038288b81c03a289381c03c289b81c03e289b81c04028a381c04228a381c04428a381c047289b81c049289b81c04c289381c04f288b81c052288381c055287b81c058287381c05b286381c05f285b81c063284b81c067284381c06b283381c070282b81c074282381c079281381c07e280b81c083280381c08927fb81c08e27f381c09327f381c09827eb81c09d27e381c0a227e381c0a627db81c0ab27d381c0af27cb81c0b327c381c0b827b381c0bd27ab81c0c2279381c0c7277381c0cd273b81c0d7200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join (Segment.join b1c0 b1c64 (by decide) (by decide)) (Segment.join b1c128 b1c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b2 : Box := ⟨24,32,192,208,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 64 9268 :=
  Segment.checked (readColumns 64 0x1908616421058e82163a0458c801629f85887d1619f05827b15f9e85787915d1e056c771591dc55e761551d85d8e070369447737b381c0d54d1e4dfce070349247c382381c0d0285381c0cd288381c0cb28ab81c0c928db81c0c6290381c0c4292b81c0c1295381c0bf297b81c0bc29a381c0ba29c381c0b729eb81c0b42a1381c0b12a3381c0ae2a5b81c0ab2a7b81c0a82aa381c0a52ac381c0a22ae381c09f2b0381c09d2b1b81c09a2b3b81c0982b5381c0972b6b81c0972b8381c0962b9b81c0972bb381c0972bc381c0982bdb81c0982beb81c09a2c0381c09b2c1381c09c2c2381c09e2c3381c0a02c3b81c0a22c4b81c0a42c5381c0a72c6381c0a92c6b81c0ad2c7381c0b02c7b81c0b42c8381c0b82c8381c0bd2c8b81c0c12c8b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c64 : Segment b2 64 128 4011 :=
  Segment.checked (readColumns 64 0x226e0702bca22e0702b8a1ee0702b4a1ae0702b0a16e0702aca10e0702aca0ce0702aca06e0702aca02e0702ac9fce0702ac9f6e0702ac9f0e0702b09eae0702b09e6e0702b49e0e0702b89dae0702bc9d4e0702c09cee0702c89c8e0702d09c0b616e2e05aebc167b0c4000001dce0703749eee0703689fce070364a08e070360a14e07035ca1ee07035ca26e070358a2ee070358a36e070358a3ce070358a42e07035ca48e07035ca4ee070360a52e070360a56e070364a5ae070368a5ee070368a62e07036ca64e070370a66e070374a66e070378a68e019a380668e3199ba0664ed197bd16e9f295bf1789a2924218096261a4c58a9016323458e8b163a24590871) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 192 5432 :=
  Segment.checked (readColumns 64 0x152a515e25458a8f1662285a68716c2145bc821702045c8e0702009cee0701fc9d4e0701f89d8e0701f89dee0701f49e2e0701f89e6e0701f89eae0701fc9eee0702009f2e0702049f4e0702089f8e0702109fae0702189fce0702209fee070228a00e070230a00e07023ca00e070244a00e070250a00e07025c9fee07026c9fae0702789f8e0702889f2e07029c9ece0702ac9e6e0702c09dee0702d89d8e0702f09d0e07030ca290f72b81c0cb38e409c0d728fbe063eef190390640e0190381c0db290381c0d7290381c0d4290381c0d1290381c0ce290381c0cb290381c0c828fb81c0c528fb81c0c328fb81c0c028f381c0be28eb81c0bc28e381c0b928db81c0b828d381c0b628cb81c0b428bb81c0b328b381c0b128ab81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c192 : Segment b2 192 256 8183 :=
  Segment.checked (readColumns 64 0x79b81c02e276381c087438b8db42e171381c02e275b81c02f278b81c02f27b381c03027db81c03127fb81c032281381c033282b81c034283b81c035285381c036285b81c038286b81c03a287381c03b287b81c03d288381c03f288381c041288381c044288381c046288381c048287b81c04b287381c04e287381c051286b81c053286381c057285b81c05a285381c05d284381c061283b81c065282b81c069282381c06e281b81c072281381c077280b81c07c280381c08127fb81c08727fb81c08c27f381c09127f381c09627eb81c09c27eb81c0a027eb81c0a527e381c0a927e381c0ae27db81c0b227d381c0b627cb81c0ba27c381c0bf27b381c0c3279b81c0c9277381c0cf272381c0db20000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join (Segment.join b2c0 b2c64 (by decide) (by decide)) (Segment.join b2c128 b2c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b3 : Box := ⟨24,32,208,224,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 64 8615 :=
  Segment.checked (readColumns 64 0x16a9515b24856e9015ba3856e8d15ba2c56c8915aa20568871592185608415720c5568315420854a811502045d8e0703692e8537b381c0d527eb81c0d2281b81c0cf284b81c0cd287381c0cb289b81c0c928c381c0c728f381c0c5291b81c0c3294381c0c0296381c0be298b81c0bc29b381c0ba29db81c0b729fb81c0b52a2381c0b22a4b81c0af2a6b81c0ad2a9381c0aa2ab381c0a72ad381c0a52af381c0a22b1381c0a02b2b81c09d2b4b81c09c2b6381c09b2b7b81c09b2b9381c09a2bab81c09a2bbb81c09b2bd381c09b2be381c09c2bfb81c09d2c0b81c09e2c1b81c0a02c2b81c0a12c3b81c0a32c4381c0a52c5381c0a82c5b81c0aa2c6b81c0ad2c7381c0b02c7b81c0b42c8381c0b82c8b81c0bc2c8b81c0c12c9381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c64 : Segment b3 64 128 4234 :=
  Segment.checked (readColumns 64 0x8a381c0ad289b81c0ac288b81c0ab287b81c0aa286b81c0a9285b81c0a9284381c0a8283381c0a8282381c0a8280b81c0a827f381c0a827e381c0a827cb81c0a827b381c0a8279b81c0a9278b81c0aa277381c0aa275b81c0ab274381c0ac272b81c0ae271381c0af26fac45b4b416a2e058ec11000077381c0dd27c381c0da27fb81c0d9282b81c0d7285b81c0d6288381c0d528ab81c0d428cb81c0d428eb81c0d3290381c0d3292381c0d3293b81c0d4294b81c0d4296381c0d4297381c0d5298b81c0d6299b81c0d629a381c0d729b381c0d829bb81c0d929c381c0da29cb81c0db29cb81c0dc29d381c0de29d380672e119c39866ceb19a3c4662f71964006470d1058270568981) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 192 4957 :=
  Segment.checked (readColumns 64 0x5da6458a92166a385a68b16ca205bc86171381c084272381c083273b81c082274b81c082276381c082277381c082278381c083279381c083279b81c08427ab81c08527b381c08727c381c08827cb81c08a27d381c08c27d381c08e27db81c09027db81c09327db81c09627db81c09927d381c09c27cb81c0a027c381c0a427b381c0a8279b81c0ac278b81c0b1277381c0b6275b81c0bc274381c0c3272b81c0cb28b415c0d828dbe4636f118e398638e018eb81c0dc28eb81c0d928eb81c0d528f381c0d228f381c0cf28f381c0cc28f381c0c928f381c0c628f381c0c428eb81c0c128eb81c0bf28e381c0bc28e381c0ba28db81c0b828d381c0b628cb81c0b428c381c0b228bb81c0b028b381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c192 : Segment b3 192 256 8375 :=
  Segment.checked (readColumns 64 0x7a381c02e276381c087438b8db42e171381c02e275b81c02e279381c02e27bb81c02f27e381c030280381c031281b81c032283381c033284b81c034285b81c035287381c037287b81c038288b81c03a289381c03c289b81c03e28a381c04028a381c04228a381c04428a381c04728a381c049289b81c04c289b81c04f289381c051288b81c054288381c058287381c05b286b81c05f285b81c063284b81c067284381c06b283381c06f282b81c074282381c079281381c07e280b81c083280381c08827fb81c08d27f381c09227eb81c09727e381c09c27e381c0a127db81c0a627d381c0aa27cb81c0af27c381c0b327bb81c0b827b381c0bd27a381c0c2278b81c0c8276b81c0cf271b81c0db20000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join (Segment.join b3c0 b3c64 (by decide) (by decide)) (Segment.join b3c128 b3c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b4 : Box := ⟨16,24,192,208,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 64 9432 :=
  Segment.checked (readColumns 64 0x6320458c801629f85887d1619f05827b15f9e857a7915d9e45707815a9e0564771571dc554761531d85d4e07036d3c7837b381c0d54a1ecdfce0703450e83382b81c0ce285b81c0cc288b81c0c928bb81c0c728e381c0c5291381c0c3293b81c0c0296381c0be298b81c0bc29b381c0b929db81c0b72a0381c0b52a2b81c0b22a4b81c0b02a7381c0ad2a9381c0ab2abb81c0a82adb81c0a62afb81c0a42b1b81c0a12b3b81c09f2b5b81c09d2b7381c09c2b8b81c09b2ba381c09b2bbb81c09a2bd381c09b2beb81c09b2bfb81c09b2c1381c09c2c2381c09d2c3381c09e2c4381c0a02c5381c0a12c6381c0a32c6b81c0a52c7b81c0a82c8381c0aa2c9381c0ae2c9b81c0b12ca381c0b52ca381c0b82cab81c0bd2cb381c0c12cb381c0c62cb381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c64 : Segment b4 64 128 3570 :=
  Segment.checked (readColumns 64 0x85381c0b6284381c0b5283381c0b5281b81c0b5280b81c0b527f381c0b527db81c0b527cb81c0b527b381c0b6279b81c0b7278381c0b7276b81c0b9274b81c0ba273381c0bb271b81c0bd2703005b6c316a32440000000001d6e0703749ece0703689fae070364a08e070360a14e070360a1ee07035ca26e07035ca2ee07035ca36e07035ca3ee070360a44e070360a4ae070360a50e070364a54e070368a58e070368a5ce07036ca60e070370a64e070374a66e070374a68e070378a68e019ab8066ae219a39c666ec5ba78a64f25ea64a5efa60a54a550361a48a3f1262a3c98e8d163a2c58e89163a1c58e86163a1058e821) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 192 5323 :=
  Segment.checked (readColumns 64 0x1649515ea3458a881662105a48116b9fc5ba7d1701f05c8e0701e89cce0701e89d2e0701e49d8e0701e49dce0701e49e0e0701e49e4e0701e89e8e0701e89ece0701ec9f0e0701f49f2e0701f89f6e0702009f8e0702089fae0702109fae0702189fce0702209fce07022c9fce0702349fce0702449fae0702509f8e07025c9f6e07026c9f2e07027c9eee07028c9eae0702a09e4e0702b49dee0702cc9d8e0702e49d2e0703009cce0703209c4e070350a2d0018c3e0630ee18cb94632e018cb81c0dc28d381c0d928d381c0d628d381c0d328cb81c0d128cb81c0ce28cb81c0cb28cb81c0c928c381c0c728bb81c0c528bb81c0c328ab81c0c128a381c0bf289b81c0be289381c0bc288381c0bb287b81c0ba286b81c0b8286381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c192 : Segment b4 192 256 8211 :=
  Segment.checked (readColumns 64 0x1dae0700a89c6e06d8a89c02a175381c02a278381c02b27b381c02b27d381c02c27f381c02d280b81c02e282381c02f283381c030284381c032285381c033285b81c035286381c037286b81c039286b81c03b286b81c03d286b81c03f286b81c042286b81c044286b81c047286381c049285b81c04c285b81c04f285381c052284b81c056284b81c059284381c05d283b81c061283381c066282b81c06a282381c06f282381c074281b81c079281b81c07f281381c084281381c08a281381c08f281381c094280b81c09a280b81c09e280b81c0a3280b81c0a7280381c0ab280381c0af27fb81c0b427eb81c0b827db81c0bc27cb81c0c127b381c0c6278b81c0cd274381c0d7200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join (Segment.join b4c0 b4c64 (by decide) (by decide)) (Segment.join b4c128 b4c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b5 : Box := ⟨16,24,208,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 64 9460 :=
  Segment.checked (readColumns 64 0x1788915e2205788615e2105788315da085748015c9fc5707e15b1f45687c1591ec5607a1569e455479175b81c0da519e4deee07034d367b380381c0cf499f4e0ee0703311283386b81c0ca289b81c0c728cb81c0c528f381c0c3292381c0c1294b81c0be297381c0bc299b81c0ba29c381c0b829eb81c0b52a0b81c0b32a3381c0b12a5b81c0ae2a7b81c0ac2aa381c0a92ac381c0a62ae381c0a42b0381c0a12b2381c09f2b4381c09c2b5b81c09a2b7381c0982b9381c0982bab81c0982bbb81c0982bd381c0982beb81c0992bfb81c0992c1381c09a2c2381c09b2c3381c09d2c4381c09e2c5381c0a02c6381c0a22c6b81c0a42c7b81c0a72c8381c0a92c9381c0ac2c9b81c0b02ca381c0b32cab81c0b72cb381c0bc2cb381c0c02cbb81c0c62cbb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c64 : Segment b5 64 128 4114 :=
  Segment.checked (readColumns 64 0x88381c0b1287381c0b0286381c0af285381c0ae284381c0ad282b81c0ad281b81c0ad280381c0ad27f381c0ad27db81c0ad27cb81c0ad27b381c0ad279b81c0ae278381c0ae276b81c0af275381c0b0273b81c0b0272b81c0b2271381c0b326f2d45b4b716aae859abf10000076b81c0dd27c381c0da27fb81c0d8283381c0d7286381c0d6288b81c0d528b381c0d528d381c0d428f381c0d4291381c0d4292b81c0d4294381c0d5295b81c0d5296b81c0d6298381c0d6299381c0d729a381c0d829b381c0d829bb81c0d929c381c0da29cb81c0db29d381c0dc29db81c0de29db80676e119d394672e919c3bc66af41993ed5e9e296c116899291c496e9525ca485769015e2345788b1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 192 5219 :=
  Segment.checked (readColumns 64 0x5726857691161a2c594871682105ac8216da005be7f171381c07e272b81c07d274381c07c275381c07c276381c07c277b81c07c278b81c07d279381c07e27a381c07f27b381c08027bb81c08227c381c08327cb81c08527d381c08727db81c08927e381c08c27e381c08f27e381c09227db81c09527d381c09827cb81c09c27c381c0a027b381c0a427a381c0a8278b81c0ad277b81c0b3276381c0b9274b81c0c0273381c0c828a425c4e07034ce34fc18d3d4636eb18db90638e018e381c0dc28e381c0d828e381c0d528e381c0d228e381c0cf28e381c0cd28e381c0ca28e381c0c728db81c0c528db81c0c228d381c0c028cb81c0be28cb81c0bc28c381c0ba28bb81c0b828b381c0b628a381c0b5289b81c0b3288b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c192 : Segment b5 192 256 8612 :=
  Segment.checked (readColumns 64 0x1dce0700a49c6e06d8a49c029175381c029278b81c02a27b381c02a27db81c02b27fb81c02c281b81c02d283381c02e284b81c02f285b81c030286b81c032287b81c033288b81c035289381c037289b81c03928a381c03b28a381c03d28a381c03f28a381c04228a381c04428a381c047289b81c049289b81c04c289381c04f288b81c052288381c055287b81c059287381c05d286381c061285b81c065285381c069284b81c06e284381c072283b81c077283381c07c282b81c081282b81c086282381c08b281b81c090281b81c095281381c09a281381c09e280b81c0a3280381c0a827fb81c0ad27f381c0b227e381c0b727cb81c0bd27b381c0c3278b81c0ca274381c0d5200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join (Segment.join b5c0 b5c64 (by decide) (by decide)) (Segment.join b5c128 b5c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b6 : Box := ⟨16,24,208,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 64 9472 :=
  Segment.checked (readColumns 64 0x5da205768615da145748315d2085728115c20056e7e15a9f45667c1589f055e7b1569e8554791531e45d6e0703693e7a37c381c0d24c1f0e00e0703391c80384381c0cb287381c0c828a381c0c628d381c0c428fb81c0c2292b81c0bf295381c0bd297b81c0bb29a381c0b929cb81c0b729f381c0b52a1b81c0b32a4381c0b12a6381c0ae2a8b81c0ac2aab81c0aa2ad381c0a72af381c0a52b1381c0a32b3381c0a02b4b81c09e2b6b81c09c2b8381c09b2ba381c09a2bbb81c09a2bcb81c09a2be381c09a2bfb81c09a2c0b81c09b2c2381c09c2c3381c09d2c4381c09e2c5381c09f2c6381c0a12c7381c0a32c8381c0a52c8b81c0a72c9b81c0aa2ca381c0ad2cab81c0b02cb381c0b32cbb81c0b72cc381c0bc2cc381c0c02ccb81c0c62ccb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c64 : Segment b6 64 128 3950 :=
  Segment.checked (readColumns 64 0x218e0702d0a14e0702cca10e0702c8a0ce0702c8a08e0702c4a02e0702c49fee0702c49f8e0702c49f4e0702c49eee0702c49e8e0702c49e4e0702c89dee0702c89d8e0702cc9d2e0702d09cce0702d49c6e0702d89c0b816e2e85b0bc16930040000001dae0703749f0e070368a00e070360a0ee07035ca1ae070358a24e070354a2ee070354a36e070354a3ee070354a46e070354a4ce070354a52e070354a58e070354a5ee070358a62e07035ca66e07035ca6ce070360a6ee070364a72e070368a74e07036ca76e070370a78e070374a78e070378a7ae019eb84678e519dba8674ef19bbd5589f29a3ed6499297c116c96293c41709325ca405748d15da2c5768a1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 192 5033 :=
  Segment.checked (readColumns 64 0x5526c57090160a2c5908716720c5a88116c9fc5bc7e1701f05c8e0701f09cee0701ec9d2e0701ec9d8e0701ec9dce0701ec9e0e0701f09e4e0701f49e6e0701f89eae0701fc9ece0702049eee0702089f0e0702109f2e0702189f4e0702209f4e07022c9f4e0702389f4e0702449f4e0702509f2e07025c9f0e07026c9eee07027c9eae07028c9e6e0702a09e2e0702b49dce0702c89d8e0702e09d2e0702fc9cce0703209c4e07034ca2aff18b3e062eee18bb98630e118c381c0de28c381c0db28cb81c0d828cb81c0d528cb81c0d228c381c0cf28c381c0cd28c381c0ca28bb81c0c828bb81c0c528b381c0c328b381c0c128ab81c0bf28a381c0bd289b81c0bb289381c0ba288381c0b8287b81c0b7287381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c192 : Segment b6 192 256 8726 :=
  Segment.checked (readColumns 64 0x1dce07009c9c6e06d8989c027175381c027278b81c02727b381c02827db81c02927fb81c029281381c02a283381c02b284381c02d285b81c02e286b81c02f287b81c031288381c033288b81c035289381c036289b81c039289b81c03b289b81c03d289b81c03f289b81c042289b81c045289381c047289381c04a288b81c04d288381c050288381c053287b81c057286b81c05b286381c05f285b81c063285381c067284b81c06c284b81c070284381c075283b81c07a283b81c07f283381c084282b81c089282b81c08e282381c093282381c098281b81c09d281b81c0a2281381c0a7280b81c0ab27fb81c0b127eb81c0b627db81c0bc27bb81c0c2279381c0c9274b81c0d5200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join (Segment.join b6c0 b6c64 (by decide) (by decide)) (Segment.join b6c128 b6c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b7 : Box := ⟨24,32,192,208,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 64 9282 :=
  Segment.checked (readColumns 64 0x62a08588811622005867e1611f45827c15f9ec57c7a15e1e45747915b9e0568781581dc55a771549d854877176b81c0d94d9e0deee070351247c37fb81c0d0283381c0ce286381c0cb289381c0c928bb81c0c728eb81c0c4291381c0c2293b81c0c0296381c0be298b81c0bb29b381c0b929db81c0b72a0381c0b42a2381c0b22a4b81c0af2a7381c0ad2a9381c0ab2abb81c0a82adb81c0a62afb81c0a32b1b81c0a12b3b81c09f2b5381c09d2b7381c09c2b8b81c09b2ba381c09b2bbb81c09a2bd381c09a2beb81c09b2bfb81c09b2c0b81c09c2c2381c09d2c3381c09e2c4381c0a02c5381c0a12c6381c0a32c6b81c0a52c7b81c0a82c8381c0aa2c9381c0ad2c9b81c0b12ca381c0b42ca381c0b82cab81c0bd2cb381c0c12cb381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c64 : Segment b7 64 128 3734 :=
  Segment.checked (readColumns 64 0x216e0702d4a14e0702d4a10e0702d0a0ae0702cca06e0702cca02e0702cc9fce0702cc9f6e0702cc9f0e0702cc9ece0702d09e6e0702d49e0e0702d49dae0702d89d4e0702e09cce0702e49c6e0702ec9c0bd16db005acc41000000000077381c0dc27c381c0da27fb81c0d8283381c0d8285b81c0d7288381c0d728ab81c0d628cb81c0d628eb81c0d7290381c0d7292381c0d7293b81c0d8295381c0d8296381c0d9297381c0d9298381c0da299381c0db29a381c0dc29ab81c0dc29b381c0dd29bb81c0de29c380670e019c39066ee857288a6ced5b26ca68f35da58a62fb5fa4ca590461240a43146223498a8b162a2458a87162a1858a841) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 192 5076 :=
  Segment.checked (readColumns 64 0x5aa545808e16422459c8616a20c5b48116f9fc5c4e0701f89cae0701f49d0e0701f09d4e0701f09dae0701ec9dee0701f09e2e0701f09e6e0701f49eae0701f89eee0701fc9f0e0702009f2e0702089f6e0702109f8e0702189f8e0702209fae0702289fae0702349fae07023c9fae0702489fae0702589f8e0702649f4e0702749f2e0702849ece0702949e8e0702a89e2e0702bc9dce0702d09d6e0702ec9d0e0703089cae0703289c0d718b3f462ef518c3a8630e318c381c0de28cb81c0db28cb81c0d828cb81c0d528cb81c0d228cb81c0cf28cb81c0cd28c381c0ca28c381c0c828bb81c0c528bb81c0c328b381c0c128ab81c0bf28a381c0bd289b81c0bc288b81c0ba288381c0b9287b81c0b8286b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c192 : Segment b7 192 256 8411 :=
  Segment.checked (readColumns 64 0x1e6e0700a89d8e0702cd6685428a51b429171381c02a275b81c02a278b81c02a27b381c02b27d381c02c27f381c02d280b81c02e282381c02f283381c030284381c032285381c033285b81c035286381c037286b81c038287381c03b287381c03d287381c03f287381c041286b81c044286b81c046286381c049286381c04c285b81c04f285381c052285381c055284b81c059284381c05d283b81c061283381c065282b81c06a282381c06e282381c073281b81c079281381c07e281381c083281381c089280b81c08e280b81c093280b81c098280381c09d280381c0a2280381c0a727fb81c0ab27fb81c0af27f381c0b327e381c0b827db81c0bd27c381c0c227ab81c0c7277b81c0ce272381c0db20000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join (Segment.join b7c0 b7c64 (by decide) (by decide)) (Segment.join b7c128 b7c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b8 : Box := ⟨24,32,208,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 64 9265 :=
  Segment.checked (readColumns 64 0x1748c15d2285748815d2185748515d20c5728215c20456e7f15b1f856a7d1599f05627b1571e8556791539e45dce070361407a37cb81c0d24c9f0e02e070339227e383b81c0cc287381c0c9289b81c0c728cb81c0c528f381c0c2292381c0c0294b81c0be297381c0bc299b81c0ba29c381c0b729eb81c0b52a0b81c0b32a3381c0b02a5b81c0ae2a7b81c0ab2aa381c0a92ac381c0a62ae381c0a32b0381c0a12b2381c09e2b3b81c09c2b5b81c09a2b7381c0992b8b81c0982ba381c0982bbb81c0982bd381c0982beb81c0992bfb81c0992c0b81c09a2c2381c09b2c3381c09d2c4381c09e2c5381c0a02c6381c0a22c6b81c0a42c7b81c0a72c8381c0aa2c9381c0ad2c9b81c0b02ca381c0b42cab81c0b72cb381c0bc2cb381c0c12cbb81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c64 : Segment b8 64 128 4323 :=
  Segment.checked (readColumns 64 0x222e0702c0a1ee0702bca1ce0702b8a18e0702b4a12e0702b0a0ee0702b0a0ae0702b0a04e0702aca00e0702ac9fae0702ac9f6e0702ac9f0e0702ac9eae0702ac9e6e0702b09e0e0702b09dae0702b49d4e0702b89cee0702bc9c8e0702c09c0b116f2cc5b4b516aadc59abc10000078381c0dc27d381c0da280b81c0d8284381c0d6287381c0d5289b81c0d528bb81c0d428e381c0d4290381c0d3291b81c0d3293b81c0d3295381c0d4296b81c0d4297b81c0d5299381c0d529a381c0d629b381c0d729c381c0d729d381c0d829db81c0d929e381c0da29eb81c0db29eb81c0dd29f381c0de29f38067ce219eb98678eb19d3c066ef619a3f55c9c29741966972924516c9425c2445728e1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 192 4943 :=
  Segment.checked (readColumns 64 0x58a6c57a92162a34598891692185ae8416e2085c081171b81c080273381c07f274b81c07f275b81c07f276b81c07f277b81c080278b81c080279b81c08127a381c08327b381c08427bb81c08527c381c08727cb81c08927d381c08b27d381c08e27db81c09127db81c09327d381c09727d381c09a27c381c09d27bb81c0a127ab81c0a6279b81c0aa278b81c0af277381c0b4275b81c0bb274381c0c2272b81c0ca28ac15c0d728cbe8632f218d3a4634e218db81c0de28db81c0da28db81c0d728db81c0d428db81c0d128db81c0ce28db81c0cb28db81c0c928db81c0c628d381c0c428d381c0c128cb81c0bf28cb81c0bd28c381c0bb28bb81c0b928b381c0b728ab81c0b528a381c0b3289381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c192 : Segment b8 192 256 8812 :=
  Segment.checked (readColumns 64 0x7a381c029276381c085428a4db429171381c029275b81c029279381c02a27bb81c02a27e381c02b280381c02c281b81c02d283381c02e284b81c02f286381c030287381c032288381c033288b81c035289381c037289b81c03928a381c03b28ab81c03d28ab81c03f28ab81c04128ab81c04428a381c04728a381c049289b81c04c289381c04f288b81c052288b81c055287b81c059287381c05d286381c061285b81c065285381c069284b81c06d284381c072283b81c076283381c07b282b81c080282381c085281b81c08a281b81c08f281381c094280b81c099280b81c09e280381c0a327fb81c0a827f381c0ad27eb81c0b227db81c0b727c381c0bd27ab81c0c3278381c0cb272381c0da20000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join (Segment.join b8c0 b8c64 (by decide) (by decide)) (Segment.join b8c128 b8c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b9 : Box := ⟨24,32,208,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 64 9281 :=
  Segment.checked (readColumns 64 0x1728a15ca205728715ca145708415c20856e8115b20056a7f15a1f85647d1581f055c7b1559e8550791521e45dce0703613a7b37cb81c0d14a9f4e02e0703351682384381c0ca287381c0c828a381c0c628d381c0c328fb81c0c1292b81c0bf295381c0bd297b81c0bb29a381c0b929cb81c0b729f381c0b52a1b81c0b22a4381c0b02a6381c0ae2a8b81c0ac2aab81c0a92acb81c0a72af381c0a52b1381c0a22b3381c0a02b4b81c09e2b6b81c09c2b8381c09b2b9b81c09a2bb381c09a2bcb81c09a2be381c09a2bfb81c09a2c0b81c09b2c2381c09c2c3381c09d2c4381c09e2c5381c09f2c6381c0a12c7381c0a32c8381c0a52c8b81c0a72c9b81c0aa2ca381c0ad2cab81c0b02cb381c0b42cbb81c0b82cc381c0bc2ccb81c0c12ccb81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c64 : Segment b9 64 128 4154 :=
  Segment.checked (readColumns 64 0x21ae0702d0a16e0702cca14e0702c8a10e0702c4a0ce0702c0a06e0702c0a02e0702bc9fce0702bc9f8e0702bc9f2e0702bc9eee0702bc9e8e0702c09e2e0702c09dce0702c09d8e0702c49d2e0702c89cce0702cc9c6e0702d09c0b616e2dc5b0ba1692f440000001e0e0703709f4e070364a04e070360a12e070358a1ce070354a28e070354a30e070350a3ae070350a42e070350a48e070350a50e070350a56e070350a5ce070354a62e070354a66e070358a6ce070358a70e07035ca74e070360a76e070364a7ae070368a7ce07036ca7ee070370a7ee070374a80e070378a80e01a038867ee719ebac678f019cbd9569d29b3f56298298c196894294c496c9125c2385728c1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 192 4770 :=
  Segment.checked (readColumns 64 0x5727057692161a30594881682145ac8316da045c080171b81c07f272b81c07e274381c07e275381c07d276381c07e277381c07e278381c07f279381c080279b81c08127ab81c08327b381c08427bb81c08627c381c08827cb81c08a27cb81c08d27cb81c09027cb81c09227cb81c09627c381c09927bb81c09d27b381c0a127a381c0a5279381c0a9278381c0ae276b81c0b4275b81c0ba274381c0c1272b81c0ca27035c628fd18abd462cec18b39062ee018bb81c0dc28bb81c0d928c381c0d628c381c0d328c381c0d128c381c0ce28bb81c0cb28bb81c0c928bb81c0c628b381c0c428ab81c0c228ab81c0c028a381c0be289b81c0bc289381c0ba288b81c0b8288381c0b7287b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c192 : Segment b9 192 256 8921 :=
  Segment.checked (readColumns 64 0x1e8e07009c9d8e0702c96483418991b426171381c026275b81c027279381c02727bb81c02827db81c02827fb81c029281b81c02a283381c02b284b81c02d285b81c02e286b81c02f287b81c031288381c033288b81c034289381c036289b81c038289b81c03b28a381c03d28a381c03f289b81c042289b81c044289b81c047289381c04a288b81c04d288b81c050288381c053287b81c057287381c05b286381c05f285b81c063285381c067284b81c06b284381c070284381c075283b81c07a283381c07e283381c084282b81c089282381c08e282381c093281b81c098281b81c09d281381c0a2280b81c0a6280381c0ab27f381c0b127e381c0b627d381c0bc27b381c0c3278b81c0cb272381c0da20000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join (Segment.join b9c0 b9c64 (by decide) (by decide)) (Segment.join b9c128 b9c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨16,32,192,224,81920,98304⟩ := (cutF 90112 (cutA 24 (cutB 208 b0_ok b1_ok) (cutB 208 b2_ok b3_ok)) (cutA 24 (cutB 208 b4_ok (cutF 94208 b5_ok b6_ok)) (cutB 208 b7_ok (cutF 94208 b8_ok b9_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
