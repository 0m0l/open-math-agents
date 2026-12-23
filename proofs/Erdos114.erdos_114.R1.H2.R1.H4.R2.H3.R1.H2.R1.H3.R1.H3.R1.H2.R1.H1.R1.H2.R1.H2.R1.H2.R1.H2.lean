import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
def b0 : Box := ⟨80,88,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14194 :=
  Segment.checked (readColumns 128 0x23ae0702b4a38e0702aca36e0702a4a34e07029ca32e070294a30e07028ca2ee070284a2ae070280a28e07027ca24e070278a1ee070274a1ae070270a16e07026ca12e070268a0ce070268a08e070268a02e0702649fce0702649f8e0702649f2e0702649ece0702649e6e0702689e0e0702689dae07026c9d4e07026c9cee0702709c8e0702749c09e16f27c5b2a1169a8c594a5160aa056eac172b805e8e07036c9fae070360a08e070358a16e070350a20e07034ca2ae070348a34e070344a3ce070340a44e07033ca4ce07033ca54e07033ca5ae07033ca60e07033ca66e07033ca6ce070340a70e070340a74e070344a7ae070348a7ee07034ca80e070350a84e070354a86e070358a8ae07035ca8ce070360a8ce070368a8ee07036ca8ee070370a8ce070378a8ce01a2b84688e61a13ac680f019ebd94c9c29d3f55e9529ac156890296c456e8d25ca285768715e2145788315e2045787f15e1f85767c15d1ec5707a15b1e0568771589d855876178381c0d7531d8deee070351407737f381c0d14d1e0e06e0703392879384381c0cc471ece1ae0703290e7f389381c0c828bb81c0c628db81c0c3290381c0c1292b81c0be295381c0bb297381c0b8299b81c0b529c381c0b229e381c0af2a0b81c0ab2a2b81c0a72a5381c0a32a7381c09f2a9381c09a2ab381c0962ad381c0932af381c0902b1381c08f2b2b81c08f2b4381c08f2b5b81c08f2b7381c0902b8b81c0912b9b81c0922bb381c0932bc381c0952bd381c0962beb81c0982bfb81c09a2c0b81c09c2c1b81c09f2c2381c0a12c3381c0a42c3b81c0a72c4b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13639 :=
  Segment.checked (readColumns 128 0x89381c036287381c035285381c034282b81c033280381c089448c8df4e0702251232379b81c0b55aa251231474b81c0dd6a8c4db231172381c031275b81c031278b81c03127b381c03227d381c03227f381c033281381c034282b81c035284b81c036285b81c037287381c038288381c03a289381c03b289b81c03d28ab81c03f28b381c04128bb81c04328c381c04528c381c04728c381c04a28c381c04c28bb81c04f28bb81c05128b381c05428ab81c057289b81c05a288b81c05e287b81c061286b81c065285b81c069284b81c06d283b81c071282b81c075281b81c07a280b81c07e280381c08327fb81c08827eb81c08c27e381c09127db81c09627d381c09b27cb81c0a027c381c0a527bb81c0ab27b381c0b027ab81c0b527a381c0bb279381c0c1277b81c0c8275381c0d12000000000000000000005faa0596a0169a6c5b29816fa545c4e07024c9cae0702489d0e0702489d4e0702449dae0702449dee0702489e2e0702489e6e07024c9eae0702509ece0702549f0e07025c9f2e0702609f6e0702689f8e0702709f8e07027c9fae0702849fae0702909fae07029c9f8e0702ac9f4e0702b89eee0702c89e8e0702dc9e0e0702f09d6e070308a2f0373b81c0c838dbf5c6e070344e3af518fbb463ee118fb81c0dc290381c0d8290381c0d3290381c0d0290b81c0cc290b81c0c9290b81c0c5290b81c0c2290b81c0bf290381c0bc290381c0b9290381c0b728fb81c0b428fb81c0b228f381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨80,88,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14021 :=
  Segment.checked (readColumns 128 0x8cb81c0b028c381c0ae28bb81c0ac28b381c0aa28ab81c0a828a381c0a6289b81c0a4288b81c0a3288381c0a2287381c0a1285b81c0a0284b81c09f283b81c09f282b81c09e281381c09e280381c09d27eb81c09d27d381c09d27c381c09d27ab81c09d279381c09e277b81c09e276381c09f274b81c09f273381c0a0271b81c0a12702885baa416c2985a6a8165aa8582af10072b805e8e0703689fce070360a0ae070358a18e070350a22e07034ca2ce070348a36e070344a40e070340a48e070340a50e070340a56e07033ca5ee07033ca64e070340a6ae070340a70e070344a74e070344a7ae070348a7ee07034ca82e07034ca86e070350a88e070354a8ce07035ca8ee070360a90e070364a92e070368a92e07036ca92e070374a92e070378a92e01a438868ee71a2bac686f052a68a82f656a4ca7afd5923ca73055aa2ca670f5c2209728615d2105768215da005767e15d1f45747c15c9e856e7915b1e0568771589d855e751551d45e0e07035d467537c381c0d24e1d8dfee0703412c77382381c0cd481e4e12e07032d127d387381c0c9289b81c0c728c381c0c428eb81c0c2290b81c0c0293381c0bd295b81c0bb298381c0b829ab81c0b529cb81c0b229f381c0af2a1b81c0ac2a3b81c0a92a6381c0a52a8381c0a22aa381c09e2acb81c09b2ae381c0972b0381c0952b2381c0922b3b81c0922b5381c0922b6b81c0922b8381c0922b9b81c0932bb381c0942bc381c0952bdb81c0962beb81c0972bfb81c0992c0b81c09b2c1b81c09d2c2b81c09f2c3b81c0a12c4b81c0a42c5381c0a72c6381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13597 :=
  Segment.checked (readColumns 128 0x89381c033287381c032285381c031282b81c088440c0e00e070221102f37d381c088440bcde6e0702d16887438b91d2e070375a82e36c0b85c6e0700b89d4e0700b89e0e0700b89eae0700bc9f4e0700bc9fce0700c0a04e0700c4a0ae0700c8a10e0700cca14e0700d0a1ae0700d4a1ee0700dca22e0700e0a24e0700e8a26e0700f0a28e0700f8a2ae070100a2ce070108a2ce070110a2ce07011ca2ce070124a2ae070130a28e07013ca26e070144a24e070150a22e070160a1ee07016ca1ae07017ca16e070188a14e070198a10e0701a8a0ce0701bca0ae0701cca06e0701dca04e0701f0a02e0702049fee0702149fce0702289fae07023c9f8e0702509f8e0702689f6e07027c9f4e0702909f2e0702a49f0e0702b89eee0702d09eae0702e49e6e0702fc9e0e07031c9d6e07034080000000000000000000172ab163a8059e9b16b25c5b89517024c5c8e0702449cce0702449d2e0702409d6e0702409dce0702449e0e0702449e4e0702489e6e07024c9eae0702509eee0702589f0e07025c9f2e0702649f4e07026c9f6e0702789f6e0702809f6e07028c9f4e0702989f2e0702a89f0e0702b49eae0702c89e4e0702d89dce0702ec9d6e070304a1d0b73b81c0c838b401c6e070340e34f718dbb8636e318e381c0dd28e381c0d928e381c0d528eb81c0d128eb81c0ce28eb81c0ca28eb81c0c728eb81c0c428eb81c0c128e381c0be28e381c0bc28e381c0b928db81c0b728db81c0b428d381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨80,88,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13770 :=
  Segment.checked (readColumns 128 0x236e0702b8a36e0702b0a34e0702a8a32e0702a0a30e070298a2ee070290a2ce070288a2ae070280a26e07027ca24e070274a20e070270a1ce07026ca18e070268a14e070264a10e070264a0ae070260a06e070260a00e07025c9fce07025c9f6e07025c9f0e07025c9eae07025c9e4e07025c9e0e07025c9dae0702609d4e0702609cce0702649c6e0702689c09b16e2705ac9d167a7858ca015fa845cae057aa89e8e07036c9fce070360a0ae070358a16e070350a22e070348a2ce070340a36e07033ca40e070334a48e070330a50e070330a56e07032ca5ee07032ca64e07032ca6ae07032ca70e07032ca76e07032ca7ae070330a7ee070334a82e070334a86e070338a8ae07033ca8ee070344a90e070348a92e07034ca94e070354a96e070358a96e070360a96e070364a96e07036ca96e070374a94e070378a92e01a439468cea1a23bc684f419f3e86750219ac2c655191051a6054e921552385548c15522855488154a1855084153a0c54483177b81c0d74d210deee07034d228837e381c0d0280b81c0ce283381c0cc285b81c0ca287b81c0c828a381c0c628c381c0c428eb81c0c2290b81c0c0293381c0be295b81c0bb298381c0b929a381c0b629cb81c0b329f381c0b12a1381c0ae2a3b81c0aa2a6381c0a72a8381c0a32aa381c0a02ac381c09d2ae381c09a2b0381c0972b1b81c0962b3381c0952b4b81c0952b6381c0952b7b81c0962b9381c0962ba381c0972bbb81c0982bcb81c0992bdb81c09b2beb81c09c2c0381c09e2c0b81c0a02c1b81c0a32c2b81c0a52c3381c0a82c4381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13283 :=
  Segment.checked (readColumns 128 0x222e0700dca1ae0700d8a12e0700d4a0ae0700d09fee070229143337d381c089448c8de6e0702d56a89448c51d2e070375a83136c8c45c8e0700c49d6e0700c49e2e0700c49ece0700c49f6e0700c89fee0700c8a06e0700cca0ee0700d0a14e0700d4a1ae0700d8a1ee0700dca24e0700e4a28e0700e8a2ce0700f0a2ee0700f8a32e070100a34e070108a36e070110a38e070118a38e070120a38e07012ca38e070134a38e070140a36e07014ca34e070154a32e070164a2ee070170a28e07017ca24e07018ca20e07019ca1ae0701aca16e0701bca12e0701cca0ee0701dca0ae0701f0a06e070200a02e0702149fee0702289fce07023c9f8e0702509f6e0702649f2e0702789f0e07028c9eee0702a09eae0702b89e8e0702cc9e6e0702e49e2e0702fc9dce07031c9d2e07034080000000000000000000000190a6168a805b09c16f2685c099172381c098273381c097274b81c097275b81c097276b81c097277b81c098278381c099279381c09a279b81c09b27a381c09d27ab81c09f27b381c0a127bb81c0a327bb81c0a627b381c0a927b381c0ac27a381c0b0279b81c0b4278381c0b8276b81c0bd275381c0c2273381c0c928a401c6e070344e30f618d3b8634e318db81c0dd28db81c0d928e381c0d528e381c0d128eb81c0ce28eb81c0ca28eb81c0c728eb81c0c428f381c0c128f381c0be28eb81c0bb28eb81c0b828eb81c0b628eb81c0b328e381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨80,88,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13612 :=
  Segment.checked (readColumns 128 0x8bb81c0b128bb81c0af28b381c0ad28ab81c0ab28a381c0a9289b81c0a7289381c0a5288b81c0a4287b81c0a2287381c0a1286381c09f285381c09e284381c09e283381c09d282381c09c280b81c09c27fb81c09b27e381c09b27d381c09b27bb81c09b27a381c09b278b81c09b277b81c09b276381c09c274b81c09c273381c09d271b81c09e27027c5b8a016ba845a2a3164a9457ea715aab05cae017ab81c0db27f381c0d8283381c0d5286381c0d4289381c0d228c381c0d028eb81c0cf290b81c0ce292b81c0cd294b81c0cd296b81c0cc298b81c0cc29a381c0cc29bb81c0cc29d381c0cc29eb81c0cd29fb81c0cd2a0b81c0ce2a2381c0cf2a3381c0cf2a3b81c0d02a4b81c0d12a5381c0d32a6381c0d42a6b81c0d52a6b81c0d72a7381c0d82a7381c0da2a7381c0db2a6b81c0dd2a6b80698e21a5398692eb1a3bc0688f51a13ec67d0219c42c6611715026054a92153a385528b154a245508715421854e84152a0c5488214fa085e0e0703592c8437bb81c0d127eb81c0cf281381c0cc283b81c0ca286381c0c8288381c0c628ab81c0c528cb81c0c328f381c0c1291b81c0bf293b81c0bc296381c0ba298b81c0b829b381c0b529db81c0b32a0381c0b12a2381c0ae2a4b81c0ab2a7381c0a82a9381c0a52ab381c0a22ad381c0a02af381c09d2b1381c09a2b3381c0992b4b81c0982b6381c0982b7b81c0972b9381c0982ba381c0982bbb81c0982bcb81c0992be381c09a2bf381c09c2c0381c09d2c1381c09f2c2381c0a12c3381c0a32c4381c0a62c4b81c0a82c5b81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13255 :=
  Segment.checked (readColumns 128 0x88b81c034286b81c033284b81c032282b81c089448c4dfee070221103037d381c088440bcde6e0702d16888440bd1d2e070375a82e36c0b85c6e0700b89d6e0700b89e2e0700b89ece0700b89f6e0700bc9fee0700bca04e0700c0a0ce0700c4a12e0700c8a18e0700cca1ce0700d4a22e0700d8a26e0700dca2ae0700e4a2ce0700eca2ee0700f4a30e0700fca32e070104a34e07010ca34e070114a34e070120a34e070128a32e070134a32e070140a30e07014ca2ce070158a28e070164a24e070174a20e070184a1ce070190a18e0701a0a14e0701b4a10e0701c4a0ce0701d4a0ae0701e8a06e0701f8a02e07020ca00e0702209fce0702349fae0702489f8e07025c9f6e0702709f4e0702849f0e07029c9eee0702b09ece0702c89e8e0702e09e4e0702f89dee0703189d4e0703408000000000000000000000018aa61672805aa9c16da645c098171b81c097272b81c096274381c096275381c096276381c096277381c097277b81c098278b81c099279381c09a279b81c09c27a381c09e27ab81c0a027ab81c0a227ab81c0a527ab81c0a827a381c0ab279b81c0af278b81c0b3277b81c0b7276381c0bc274b81c0c2273381c0c8286419c6e070344e26f918b3c062ce518bb81c0de28bb81c0db28c381c0d728c381c0d328cb81c0d028cb81c0cc28cb81c0c928cb81c0c628d381c0c328cb81c0c028cb81c0be28cb81c0bb28cb81c0b828c381c0b628c381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨88,96,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14204 :=
  Segment.checked (readColumns 128 0x8eb81c0ae28e381c0ac28db81c0aa28d381c0a828cb81c0a628c381c0a428bb81c0a228b381c0a028ab81c09f289b81c09d288b81c09c287b81c09b286b81c09a285b81c09a284381c099283381c098281b81c098280b81c09827f381c09827db81c09827cb81c09827b381c098279b81c098278381c098276b81c099275381c09a273b81c09a272381c09b2702705ba9e16c27c5a4a1164a8c580a515baa45d4e0703789ece0703689fee070360a0ce070358a18e070350a24e070348a2ee070344a38e070340a40e07033ca48e070338a50e070338a56e070338a5ee070338a64e070338a6ae070338a6ee070338a74e07033ca78e070340a7ee070344a82e070344a84e070348a88e070350a8ce070354a8ee070358a90e07035ca92e070360a92e070368a92e07036ca92e070374a92e070378a90e01a3b8c68ce71a23b0684f119fbdd4a9b29dbfd5c9329b41d648f29744d6a8c25ba245728615d2105748215d2005747f15c9f45707c15b1e856a791591e056077172b81c0de551dcde2e070359487737c381c0d34f1e0dfce0703413079381b81c0ce491e8e10e070331187d386b81c0ca289381c0c828b381c0c528db81c0c328fb81c0c1292381c0be294b81c0bb297381c0b8299b81c0b529bb81c0b229e381c0af2a0381c0ab2a2b81c0a72a4b81c0a32a7381c09f2a9381c09a2ab381c0962ad381c0932af381c0902b0b81c08f2b2b81c08f2b4381c08f2b5b81c0902b7381c0902b8381c0912b9b81c0922bab81c0942bc381c0952bd381c0972be381c0982bf381c09a2c0381c09c2c1381c09f2c2381c0a12c3381c0a42c3b81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13591 :=
  Segment.checked (readColumns 128 0x22ae0700e0a24e0700d8a1ce0700d4a12e0700d0a08e070229143337fb81c08a450ccdf2e0702d56a89448c91e2e07032d96b55aa251231573b81a83126d0c45cae0700c49d8e0700c49e2e0700c49ece0700c89f6e0700c89fee0700cca06e0700d0a0ce0700d4a12e0700d8a18e0700dca1ce0700e0a20e0700e8a24e0700eca28e0700f4a2ae0700fca2ee070104a2ee07010ca30e070114a32e07011ca32e070128a32e070130a30e07013ca30e070144a2ee070150a2ce07015ca28e070168a24e070178a1ee070184a1ae070194a16e0701a4a12e0701b4a0ee0701c4a0ae0701d4a06e0701e8a04e0701f8a00e07020c9fee0702209fae0702309f8e0702449f6e0702589f4e07026c9f2e0702809f0e0702989eee0702ac9ece0702c09e8e0702d49e6e0702ec9e2e0703049dce0703249d0e07034c800000000000000000000184a9166a845a89d16da685c097171b81c096273381c095274b81c095275b81c094276b81c094277b81c095278b81c095279b81c09627ab81c09727bb81c09927c381c09a27cb81c09c27d381c09e27db81c0a027e381c0a327e381c0a627e381c0a927db81c0ac27cb81c0b027b381c0b4279b81c0b9277b81c0be286c2dd4e07030ce2d0173381c0ca38d3edc4e07034ce3af318f3a863ce018f381c0db28fb81c0d628fb81c0d228fb81c0ce290381c0cb290381c0c7290381c0c4290381c0c1290381c0be28fb81c0bb28fb81c0b828fb81c0b628f381c0b328f381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨88,96,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14027 :=
  Segment.checked (readColumns 128 0x8cb81c0b128c381c0af28bb81c0ac28b381c0aa28ab81c0a928a381c0a7289b81c0a5289381c0a3288b81c0a2287b81c0a0286b81c09f285b81c09f284b81c09e283381c09d282381c09d281381c09c27fb81c09c27eb81c09c27d381c09c27bb81c09c27a381c09c279381c09c277b81c09c276381c09d274b81c09e273381c09e271b81c09f2702845b8a216c28c5a4a5165aa0580ac10075381c0de27bb81c0da280381c0d7283b81c0d5286b81c0d4289b81c0d228c381c0d128eb81c0d0290b81c0cf292b81c0cf294b81c0cf296b81c0ce298381c0ce29a381c0cf29bb81c0cf29cb81c0cf29e381c0d029f381c0d12a0b81c0d12a1b81c0d22a2b81c0d32a3381c0d42a4381c0d52a4b81c0d62a5381c0d82a5b81c0d92a6381c0da2a6381c0db2a6381c0dd2a5b81c0de2a5b80694e41a43a068eed1a2bc94a982a13e1589229fbfd608d29d41d688a29a4456c8725ba145708315ca045727f15c1f85707c15b9ec56c7a15a1e0564771581d855a75172b81c0de541d8de4e070359427637cb81c0d24d9dcdfee07033d2878382381c0cd471ece12e0703290881387381c0c8289b81c0c628bb81c0c428e381c0c2290b81c0c0292b81c0bd295381c0ba297b81c0b829a381c0b529cb81c0b229eb81c0af2a1381c0ac2a3b81c0a92a5b81c0a52a8381c0a22aa381c09e2ac381c09b2ae381c0972b0381c0952b2381c0932b3b81c0922b5381c0922b6b81c0922b8381c0922b9b81c0932bab81c0942bc381c0952bd381c0962beb81c0982bfb81c0992c0b81c09b2c1b81c09d2c2b81c09f2c3b81c0a22c4381c0a42c5381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13555 :=
  Segment.checked (readColumns 128 0x8ab81c035289381c033287381c032284b81c031282381c088440c0dfee070221103037cb81c0b45a221102f478b81c0ca652d16887438b95cee0698b89b42e172381c02e275b81c02e278b81c02e27b381c02f27d381c02f27f381c030281381c031282b81c032284381c033285b81c034286b81c035287b81c037288b81c038289b81c03a28a381c03c28ab81c03e28b381c04028b381c04228b381c04428b381c04728b381c04928b381c04c28ab81c04f28a381c051289b81c054288b81c058288381c05b287381c05f286381c062285381c066284381c06a283381c06f282b81c073281b81c077281381c07c280381c08127fb81c08527f381c08a27eb81c08f27e381c09427db81c09a27d381c09f27cb81c0a427c381c0a927bb81c0af27b381c0b427ab81c0ba279381c0c0277b81c0c8274b81c0d220000000000000000000005e2ac592a2168a745b09916f25c5c4e0702549cae0702509cee0702509d4e0702509d8e0702509dce0702509e0e0702549e4e0702549e8e07025c9eae0702609eee0702649f0e07026c9f2e0702749f2e0702809f4e0702889f4e0702949f2e0702a09f0e0702ac9eee0702bc9e8e0702cc9e2e0702e09dce0702f49d4e07030ca1f0773381c0ca38b3f5c4e07034ce32f418d3b0634e018db81c0dc28db81c0d828db81c0d428e381c0d028e381c0cd28e381c0c928e381c0c628e381c0c328e381c0c028e381c0bd28db81c0bb28db81c0b828d381c0b528d381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨88,96,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13779 :=
  Segment.checked (readColumns 128 0x8db81c0b028d381c0ad28d381c0ab28cb81c0a928c381c0a728bb81c0a528b381c0a328ab81c0a128a381c09f289381c09e288b81c09c287b81c09b286b81c09a285b81c099284b81c098283b81c097282b81c097281381c096280381c09627eb81c09627d381c09627c381c09627ab81c096279381c096277b81c096276381c096274b81c097273381c097271b81c0982702645b69a16aa6c59a9c162a7857a9f175381c0de27bb81c0da27fb81c0d7283b81c0d5286b81c0d3289b81c0d128c381c0cf28eb81c0ce290b81c0cc292b81c0cb294b81c0cb296b81c0ca298381c0ca29a381c0c929bb81c0c929d381c0ca29e381c0ca29fb81c0cb2a0b81c0cb2a1b81c0cc2a2b81c0cd2a3b81c0ce2a4b81c0cf2a5381c0d02a6381c0d22a6b81c0d32a6b81c0d52a7381c0d62a7381c0d82a7381c0da2a6b81c0db2a6b81c0dd2a6380696e21a4b98690eb1a2bc0686f61a03f06770319ac346531c104ea6c5489215323854e8c153a2854c8815321854884172b81c0de4f214de2e0703552c8837bb81c0d227eb81c0cf280b81c0cd283381c0cb285381c0c9287b81c0c8289b81c0c628bb81c0c428e381c0c2290381c0c0292b81c0be295381c0bb297b81c0b929a381c0b629c381c0b329eb81c0b12a1381c0ae2a3381c0aa2a5b81c0a72a7b81c0a42aa381c0a02ac381c09d2ae381c09a2afb81c0972b1b81c0962b3381c0962b4b81c0952b6381c0962b7b81c0962b8b81c0962ba381c0972bb381c0982bcb81c09a2bdb81c09b2beb81c09d2bfb81c09f2c0b81c0a12c1b81c0a32c2b81c0a62c3381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13227 :=
  Segment.checked (readColumns 128 0x8a381c038288b81c037286b81c036284381c035282381c08a450d0dfce070229143337c381c0b55aa251232478b81c0cb65ad56a89448c95cee06a0c49b431172b81c031276381c031279381c03127bb81c03127db81c032280381c033281b81c033283b81c034285381c035286b81c036288381c038289381c03928a381c03b28b381c03c28c381c03e28cb81c04028db81c04228e381c04428e381c04628eb81c04828eb81c04b28eb81c04d28eb81c05028e381c05328db81c05628d381c05928bb81c05c28ab81c060289b81c063288381c067287381c06b285b81c06f284b81c073283b81c078282b81c07c281b81c081280b81c08527fb81c08a27eb81c08f27e381c09427d381c09927cb81c09e27c381c0a327b381c0a927ab81c0ae279b81c0b4279381c0ba278381c0c0276b81c0c8273b81c0d320000000000000000000000006529c5a4a216ca7c5be9d171381c09b272b81c09a273b81c09a274b81c09a275b81c09a276b81c09a277b81c09b278381c09c279381c09e279b81c09f27a381c0a127ab81c0a327ab81c0a527b381c0a827ab81c0ab27ab81c0ae279b81c0b1279381c0b5277b81c0ba276381c0be274b81c0c4272b81c0cb289bf9c4e07034ce2ef418c3b0632e018d381c0dc28d381c0d828db81c0d428db81c0d028e381c0cd28e381c0c928e381c0c628e381c0c328e381c0c028e381c0bd28e381c0ba28e381c0b728e381c0b528e381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨88,96,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13619 :=
  Segment.checked (readColumns 128 0x22ee0702c8a2ce0702c0a2ce0702b8a2ae0702b0a28e0702a8a26e0702a0a24e070298a22e070290a20e07028ca1ce070284a1ae070280a16e070278a12e070274a0ee070270a0ae07026ca06e07026ca02e0702689fce0702689f8e0702689f2e0702689ece0702649e8e0702689e2e0702689dce0702689d6e0702689d0e07026c9cae07026c9c4e0702709be9d16da785ac9f16828458ea315f294568aa175381c0de27bb81c0da280381c0d7284381c0d5287381c0d328a381c0d128cb81c0d028f381c0ce291b81c0cd293b81c0cc295b81c0cc297b81c0cb299381c0cb29b381c0cb29cb81c0cb29e381c0cb29f381c0cb2a0b81c0cc2a1b81c0cd2a2b81c0cd2a3b81c0ce2a4b81c0cf2a5b81c0d02a6b81c0d12a7381c0d32a7b81c0d42a8381c0d52a8381c0d72a8381c0d92a8381c0da2a8381c0dc2a7b81c0de2a738069ae31a63a0694ec1a43c468cf71a1bf467f0419cc346611910512485488e152a2c54a89152a1c54886151a1054283172b81c0dd4da10de2e070355228937c381c0d127f381c0ce281b81c0cc283b81c0ca286381c0c8288381c0c628a381c0c428cb81c0c228eb81c0c0291381c0be293b81c0bc295b81c0ba298381c0b829ab81c0b529d381c0b329fb81c0b02a2381c0ae2a4381c0ab2a6b81c0a82a8b81c0a52ab381c0a22ad381c0a02af381c09d2b1381c09a2b2b81c0992b4381c0982b5b81c0982b7381c0982b8b81c0982ba381c0982bb381c0992bcb81c09a2bdb81c09b2bf381c09c2c0381c09d2c1381c09f2c2381c0a12c3381c0a32c3b81c0a62c4b81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13214 :=
  Segment.checked (readColumns 128 0x228e0700d8a22e0700d0a1ae0700cca12e0700c8a08e070225123137fb81c088440c0df0e0702d16888440bd1e2e07032994b45a221102f573b81a62e26d0b85c8e0700b89d6e0700b89e2e0700b89ece0700b89f6e0700bc9fee0700c0a06e0700c0a0ce0700c4a12e0700c8a18e0700cca1ee0700d4a22e0700d8a26e0700e0a2ae0700e4a2ce0700eca30e0700f4a32e0700fca34e070104a34e07010ca34e070114a36e070120a34e07012ca34e070134a32e070140a30e07014ca2ee070158a2ae070168a26e070174a20e070184a1ce070194a18e0701a4a14e0701b4a10e0701c4a0ce0701d4a0ae0701e8a06e0701f8a02e07020ca00e0702209fce0702349fae0702489f8e07025c9f4e0702709f2e0702889f0e07029c9eee0702b49eae0702cc9e6e0702e49e2e0702fc9dce07031c9d0e07034880000000000000000000000018ea71682845ae9e16ea705c09a172381c099273381c099274381c099275381c099276381c099277381c09a277b81c09b278b81c09d279381c09e279b81c0a027a381c0a227a381c0a427a381c0a727a381c0aa279b81c0ad279381c0b1278381c0b5277381c0b9275b81c0be274381c0c4272b81c0ca286c09c4e07034ce26f618a3b862ae318b381c0dd28b381c0d928bb81c0d628bb81c0d228c381c0cf28c381c0cb28c381c0c828c381c0c528c381c0c228c381c0bf28c381c0bc28c381c0ba28c381c0b728c381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨80,88,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13874 :=
  Segment.checked (readColumns 128 0x8ab81c0b228a381c0b0289b81c0af289381c0ad288b81c0ab288381c0a9287381c0a8286b81c0a6285b81c0a5284b81c0a4283b81c0a4282b81c0a3281b81c0a2280381c0a227f381c0a227db81c0a127cb81c0a127b381c0a1279b81c0a2278381c0a2277381c0a2275b81c0a3274381c0a4272b81c0a5271381c0a626fa9c5b6a916baac5a2ad1652c440001cae017ab81c0da27f381c0d7283381c0d6286381c0d4289381c0d328c381c0d228eb81c0d1290b81c0d1292b81c0d0294b81c0d0296b81c0d0298381c0d029a381c0d029bb81c0d129cb81c0d129e381c0d229fb81c0d32a0b81c0d32a1b81c0d42a2b81c0d52a3b81c0d62a4381c0d72a4b81c0d82a5381c0d92a5b81c0da2a6381c0dc2a6381c0dd2a6381c0de2a5b80694e31a4b9c690ec5325ca8cf156244a88f658a34a82fd5a228a7b055b21ca6f0e5c214a5b1c5ca089748015d1fc5747d15c9f05727b15c1e456e7815a9dc566761589d455e741561d054e74178b81c0d6501d0df2e070345327637fb81c0ce499dce0ae070331167a385381c0ca287b81c0c728a381c0c528cb81c0c328f381c0c1291b81c0bf293b81c0bc296381c0ba298b81c0b729b381c0b429db81c0b22a0381c0af2a2381c0ac2a4b81c0aa2a7381c0a72a9381c0a42ab381c0a12adb81c09e2afb81c09b2b1381c0982b3381c0962b5381c0952b6b81c0952b8381c0942b9b81c0952bb381c0952bc381c0952bdb81c0962beb81c0972c0381c0992c1381c09a2c2381c09c2c3381c09e2c4381c0a02c5381c0a22c5b81c0a42c6b81c0a72c7381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13557 :=
  Segment.checked (readColumns 128 0x224e0700c0a1ce0700bca14e0700b8a0ae07021d0e2d380381c086430b0df4e0702cd6686430b11e6e07032994b359a190c2b574b81c0dd698acdb02b171b81c02b275381c02b278381c02b27ab81c02c27cb81c02c27eb81c02d280b81c02e282381c02f283b81c030285381c031286381c032287381c034287b81c035288b81c037289381c039289b81c03b289b81c03d28a381c03f28a381c04128a381c044289b81c046289b81c049289381c04c288b81c04f288381c052287b81c055287381c058286381c05c285381c060284b81c064283b81c068283381c06c282b81c071282381c075281381c07a280b81c07f280381c083280381c08827fb81c08d27f381c09327eb81c09827eb81c09d27e381c0a227db81c0a727d381c0ad27cb81c0b227bb81c0b827ab81c0be278b81c0c6275b81c0cf200000000000000000000061a8459a9b16a25c5b49416fa485c4e0702449cae0702409d0e0702409d4e0702409d8e0702409dee0702409e0e0702449e4e0702489e8e07024c9eae0702549ece0702589eee0702609f0e0702689f2e0702749f2e07027c9f2e0702889f0e0702949eee0702a49ece0702b49e6e0702c49e2e0702d89dae0702ec9d4e0703009cce07031ca210471b81c0d038abe462ef018bb98630e018c381c0db28c381c0d728cb81c0d328cb81c0d028cb81c0cc28cb81c0c928cb81c0c628cb81c0c428c381c0c128c381c0be28c381c0bc28bb81c0b928bb81c0b728b381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨80,88,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13726 :=
  Segment.checked (readColumns 128 0x222e0702d8a20e0702d0a1ee0702c8a1ce0702c0a18e0702b8a16e0702b4a14e0702aca12e0702a8a0ee0702a4a0ae0702a0a06e0702a0a00e07029c9fce0702989f8e0702989f2e0702989ece0702989e8e0702989e2e0702989dce07029c9d6e07029c9d2e0702a09cce0702a49c6e0702a89c0ab16e2b45b0af16a2c459cb51000000733805eae0703689fee07035ca0ee070354a1ae070350a26e07034ca32e070348a3ce070344a44e070344a4ee070344a56e070344a5ee070344a64e070344a6ae070344a70e070344a76e070348a7ce07034ca82e07034ca86e070350a8ae070354a8ee070358a92e07035ca94e07035ca98e070360a9ae070368a9ce07036ca9ce070370a9ce070374a9ce070378a9ce01a6b90698e853a4ca96ed56238a92f15822ca8ef759a20a88fd5aa14a81045ba0ca770d5c204a67185c9fc9727d15c9f05727b15c1e456e7815b1dc56a761599d4562741579d0558731549c854873178b81c0d54e9d0df4e0703412c75380381c0cd479dce0ce0703290a7d385b81c0c8288381c0c628ab81c0c428d381c0c228fb81c0bf292381c0bd294b81c0bb297381c0b9299b81c0b629c381c0b429e381c0b12a0b81c0af2a3381c0ac2a5b81c0aa2a7b81c0a72aa381c0a52ac381c0a22aeb81c0a02b0b81c09d2b2b81c09b2b4381c0992b6381c0982b7b81c0972b9381c0972bab81c0972bc381c0972bdb81c0972beb81c0982c0381c0992c1381c09a2c2b81c09b2c3b81c09d2c4b81c09e2c5b81c0a02c6b81c0a22c7381c0a52c8381c0a82c8b81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13551 :=
  Segment.checked (readColumns 128 0x224e0700b4a1ce0700b0a14e0700aca0ae0702150a2a380381c085428a8df4e0702cd6685428a51e6e07032592b2592110828574b81c0dd698a0db028171b81c028275381c028278381c02827ab81c02927cb81c02927eb81c02a280381c02b281b81c02c283381c02d284b81c02e285b81c02f286b81c031287381c033288381c034288b81c036288b81c038289381c03a289381c03c289381c03f289381c041289381c044288b81c046288381c049288381c04c287b81c04f287381c052286381c056285b81c05a285381c05d284381c061283b81c066283381c06a282b81c06e282381c073281b81c078281381c07c281381c081280b81c086280381c08c280381c09127fb81c09627f381c09b27f381c0a127eb81c0a627e381c0ab27db81c0b127cb81c0b727b381c0bd279b81c0c5276381c0cf2000000000000000000000602845949b168a585ae9416ea445c090172381c08f273b81c08f274b81c08f275b81c08f276b81c08f277b81c090278b81c091279b81c09227a381c09427ab81c09527b381c09727bb81c09927bb81c09c27c381c09e27bb81c0a127bb81c0a527b381c0a827a381c0ac279381c0b0278381c0b5276b81c0ba275381c0c0273381c0c7271b81c0d0288bf0626f3189ba0628e018a381c0dc28a381c0d928ab81c0d528ab81c0d228ab81c0cf28ab81c0cc28ab81c0c928ab81c0c628a381c0c328a381c0c1289b81c0be289b81c0bc289381c0ba289381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨80,88,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13435 :=
  Segment.checked (readColumns 128 0x89b81c0b4289381c0b2288b81c0b0288b81c0ae288381c0ac287b81c0aa286b81c0a9286381c0a7285b81c0a5285381c0a4284381c0a3283381c0a2282381c0a1281381c0a127fb81c0a027eb81c0a027db81c09f27c381c09f27ab81c09f279b81c09f278381c09f276b81c0a0275381c0a0274381c0a1272b81c0a1271381c0a226fa8c5b6a516ba985a2a8164aac57cb010072b805eae0703689fee07035ca0ee070354a1ae07034ca26e070348a32e070344a3ce07033ca44e07033ca4ee070338a56e070334a5ee070334a64e070334a6ce070334a72e070334a78e070334a7ce070338a82e070338a86e07033ca8ce07033ca90e070340a94e070344a96e070348a9ae07034ca9ce070354a9ee070358aa0e07035caa0e070364aa0e070368aa0e070370aa0e070374a9ee01a738c69ae71a63b0694f11a3bd868afc1a0c0c6790b19a4593e96251a4454c8d153a2855088153a1c54c85152a10548831512045408014da045e0e070355248537c381c0d027f381c0cd281b81c0cb284381c0c9286b81c0c7289381c0c528b381c0c328db81c0c128fb81c0bf292381c0bd294b81c0bb297381c0b9299b81c0b729c381c0b529e381c0b22a0b81c0b02a3381c0ae2a5b81c0ab2a7b81c0a92aa381c0a62ac381c0a42ae381c0a12b0b81c09f2b2381c09d2b4381c09b2b5b81c09a2b7381c09a2b8b81c09a2ba381c0992bbb81c09a2bcb81c09a2be381c09b2bf381c09c2c0b81c09d2c1b81c09e2c2b81c0a02c3b81c0a22c4b81c0a42c5b81c0a62c6381c0a92c7381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13243 :=
  Segment.checked (readColumns 128 0x88b81c031286b81c030284b81c02f282b81c087438b8e00e07021d0e2d37d381c0b359a190c2c479b81c0ca652cd6686430b15d2e070375a62b36c0ac5c6e0700ac9d4e0700ac9e0e0700ac9eae0700ac9f4e0700b09fce0700b0a04e0700b4a0ae0700b8a10e0700bca16e0700c0a1ce0700c8a20e0700cca24e0700d4a26e0700d8a2ae0700e0a2ce0700e8a2ee0700f0a2ee0700f8a30e070100a30e07010ca30e070114a2ee070120a2ee070128a2ce070134a2ae070140a28e07014ca24e07015ca20e070168a1ee070178a1ae070188a16e070198a12e0701a8a10e0701bca0ce0701cca0ae0701e0a06e0701f0a04e070204a02e070218a00e07022c9fce0702409fae0702549f8e07026c9f6e0702809f4e0702949f2e0702ac9eee0702c49ece0702dc9e8e0702f49e0e0703149d4e07033c80000000000000000000000182a616627c5a69b16ca605be97171381c096272381c095273b81c095274b81c095275b81c095276b81c096277381c097278381c098278b81c099279381c09b279b81c09d27a381c09f27a381c0a127a381c0a4279b81c0a7279b81c0aa279381c0ae278381c0b2277381c0b7275b81c0bc274b81c0c1273381c0c8271b81c0d02873f0622f21893a0626e0189b81c0dc28a381c0d928a381c0d528ab81c0d228ab81c0ce28ab81c0cb28ab81c0c828ab81c0c628ab81c0c328ab81c0c028ab81c0bd28ab81c0bb28a381c0b928a381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨80,88,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13253 :=
  Segment.checked (readColumns 128 0x87b81c0b7287381c0b5286b81c0b3286381c0b1285b81c0b0285381c0ae284b81c0ac284381c0ab283b81c0a9282b81c0a8281b81c0a7280b81c0a627fb81c0a527eb81c0a527db81c0a427c381c0a427b381c0a4279b81c0a4278b81c0a4277381c0a4275b81c0a5274b81c0a5273381c0a6271b81c0a627029c5baa916caa85a8ac167abc58eb310000733805ece070368a00e07035ca0ee070354a1ce07034ca28e070348a34e070344a3ee070340a48e07033ca50e070338a58e070338a60e070338a68e070338a6ee070338a74e070338a7ae070338a80e070338a86e07033ca8ae070340a90e070340a94e070344a98e070348a9ae07034ca9ee070350aa0e070354aa2e070358aa4e070360aa4e070364aa6e07036caa4e070370aa4e070378aa4e01a8b906a0e81a73b4698f21a53dc68efd1a240c67f0b4fa4ca731551a3c94a8b15322454e87153a1454c84152a0c546821512045408014e9fc53081178b81c0d427cb81c0cf27fb81c0cc282381c0c9284b81c0c7287381c0c5289b81c0c328bb81c0c128e381c0bf290b81c0be292b81c0bc295381c0ba297b81c0b829a381c0b529cb81c0b429f381c0b22a1b81c0b02a4381c0ad2a6b81c0ab2a8b81c0a92ab381c0a72ad381c0a52afb81c0a32b1b81c0a02b3b81c09e2b5381c09d2b6b81c09c2b8b81c09c2ba381c09b2bbb81c09b2bcb81c09b2be381c09c2bfb81c09c2c0b81c09d2c1b81c09e2c3381c09f2c4381c0a12c5381c0a22c6381c0a42c6b81c0a62c7b81c0a92c8381c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13230 :=
  Segment.checked (readColumns 128 0x222e0700b8a1ae0700b4a12e0700b0a0ae0702190c2b380381c085428a8df4e0702cd6685428a51e6e07032994b359a150a29574b81c0dd698a0db028171b81c028275381c028278381c02827ab81c02827d381c02927f381c029280b81c02a282b81c02b284381c02c285381c02d286b81c02f287b81c030288381c032289381c033289b81c03528a381c03728ab81c03928ab81c03b28b381c03d28b381c04028b381c04228ab81c04528ab81c04828a381c04b289b81c04e289381c051288b81c054287b81c058287381c05c286381c060285b81c064284b81c068284381c06c283381c071282b81c075282381c07a281b81c07f281381c084280b81c089280381c08e27fb81c09427f381c09927eb81c09e27e381c0a427db81c0a927cb81c0af27bb81c0b527ab81c0bc278b81c0c4275b81c0cf2000000000000000000000005f2985929f168a685ae9816ea585c095172381c094273381c094274381c094275381c094276381c095276b81c096277b81c097278381c098278b81c09a279381c09c279381c09e279b81c0a0279b81c0a3279381c0a6279381c0aa278b81c0ad277b81c0b1276b81c0b6275b81c0bb274381c0c1273381c0c7271b81c0d0282c0c618f5186bb061ce2187b81c0de287b81c0da288381c0d7288381c0d4288b81c0d1288b81c0ce288b81c0cb288b81c0c8288b81c0c5288b81c0c3288b81c0c0288381c0be288381c0bc287b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨88,96,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13884 :=
  Segment.checked (readColumns 128 0x22ae0702cca28e0702c4a26e0702bca24e0702b4a22e0702b0a20e0702a8a1ee0702a0a1ce07029ca18e070294a16e070290a12e07028ca0ee070288a08e070284a04e070284a00e0702809fae0702809f6e0702809f0e0702809ece0702809e6e0702809e0e0702809dae0702849d4e0702849d0e0702889cae07028c9c4e0702909bea516da9c5aca9168aac592af1000075381c0dd27bb81c0d9280381c0d7284381c0d5287381c0d328a381c0d228cb81c0d128f381c0d0291b81c0d0293b81c0cf295b81c0cf297b81c0cf299381c0cf29ab81c0cf29c381c0d029db81c0d029f381c0d12a0381c0d12a1b81c0d22a2b81c0d32a3b81c0d42a4b81c0d52a5381c0d62a6381c0d72a6b81c0d82a7381c0d92a7381c0da2a7381c0dc2a7381c0dd2a738069ae01a6b90696e91a53b54a952a43c9568f2a2be15e8b2a13fd648829f4196a8629c43d6c83296c796e8125c1fc5707e15c1f056e7b15b1e856a791599dc564761581d855a751559d05cae0703794a74379381c0d54f1d4df4e0703452e76380381c0ce489e0e0ae07032d127c385381c0c9287b81c0c728a381c0c528cb81c0c328eb81c0c0291381c0be293b81c0bc296381c0b9298381c0b729ab81c0b429d381c0b229fb81c0af2a2381c0ac2a4381c0a92a6b81c0a62a9381c0a32ab381c0a02ad381c09d2af381c09b2b1381c0982b3381c0962b4b81c0952b6381c0952b7b81c0942b9381c0952bab81c0952bc381c0962bd381c0962beb81c0972bfb81c0992c1381c09a2c2381c09c2c3381c09e2c4381c0a02c4b81c0a22c5b81c0a52c6b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13521 :=
  Segment.checked (readColumns 128 0x22ae0700c8a24e0700c4a1ce0700bca12e0700b8a08e07021d0e2e37fb81c087438b4df2e0702cd6686430b11e2e07032994b359a190c2c573b81a62b26c8ac5c8e0700ac9d6e0700ac9e0e0700ac9eae0700b09f4e0700b09fce0700b4a02e0700b8a08e0700bca0ee0700c0a14e0700c4a18e0700cca1ce0700d0a20e0700d8a22e0700dca24e0700e4a26e0700eca28e0700f4a28e0700fca28e070108a28e070110a28e070118a28e070124a26e070130a24e07013ca22e070148a20e070154a1ce070164a18e070170a16e070180a12e070190a10e0701a0a0ce0701b0a0ae0701c4a08e0701d4a04e0701e8a02e0701fca00e07020c9fee0702209fce0702349fce07024c9fae0702609f8e0702749f6e0702889f4e0702a09f2e0702b49f0e0702cc9ece0702e49e8e0702fc9e0e07031c9d2e070348800000000000000000000018ca2167a745ac9916da585c095171b81c094273381c093274b81c093275b81c093276b81c093277b81c094278b81c094279381c09627a381c09727ab81c09827b381c09a27bb81c09c27c381c09f27c381c0a127c381c0a427c381c0a727bb81c0ab27ab81c0ae279b81c0b3278381c0b7276b81c0bc274b81c0c2273381c0c9288405c4e07034ce2af618b3b862ce318bb81c0dd28bb81c0d928bb81c0d528c381c0d228c381c0ce28c381c0cb28c381c0c828c381c0c528c381c0c228c381c0c028bb81c0bd28bb81c0ba28b381c0b828b381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨88,96,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13746 :=
  Segment.checked (readColumns 128 0x88b81c0b6288381c0b4287b81c0b2287381c0b1286b81c0af286381c0ad285381c0ac284b81c0aa284381c0a9283381c0a7282381c0a7281381c0a6280381c0a527f381c0a527db81c0a427cb81c0a427b381c0a4279b81c0a4278b81c0a5277381c0a5275b81c0a5274381c0a6272b81c0a7271b81c0a82702a45b8aa16c2b05a6af1672c8588b910000075381c0dd27c381c0d9280b81c0d6284b81c0d5287b81c0d328ab81c0d228d381c0d128fb81c0d1292381c0d0294381c0d0296381c0d0298381c0d029a381c0d029bb81c0d029d381c0d029eb81c0d12a0381c0d12a1b81c0d22a2b81c0d32a3b81c0d42a4b81c0d52a5b81c0d52a6b81c0d62a7381c0d72a7b81c0d82a8381c0da2a8b81c0db2a8b81c0dc2a8b81c0dd2a8b806a0e11a7b9469ce953244a9aee55a34a96f357a24a92f959218a8cff5a210a85065aa08a7b0f5b200a691a5b9f896e7c15b9ec56c7a15b1e0568771599d8562751581d455a741559cc55073172b81c0dd511ccde6e070351367437db81c0d04a1d8e02e0703311a78383381c0ca285b81c0c8288381c0c528ab81c0c328d381c0c128f381c0bf291b81c0bd294381c0bb296b81c0b8299381c0b629bb81c0b329e381c0b12a0b81c0af2a2b81c0ac2a5381c0aa2a7b81c0a72a9b81c0a42ac381c0a22ae381c09f2b0381c09d2b2381c09a2b4381c0982b6381c0972b7b81c0972b9381c0972bab81c0972bc381c0972bd381c0972beb81c0982c0381c0992c1381c09a2c2381c09b2c3381c09d2c4381c09e2c5381c0a02c6381c0a32c7381c0a52c7b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13513 :=
  Segment.checked (readColumns 128 0x8ab81c02f288b81c02e287381c02d284b81c086430b0e08e0702190c2b37fb81c085428a8df2e0702cd6685428a51e4e07032994b359a150a29573b81a42826c8a05c8e0700a09d4e0700a09e0e0700a49eae0700a49f2e0700a49fae0700a8a02e0700aca08e0700b0a0ee0700b4a12e0700b8a16e0700c0a1ae0700c4a1ee0700cca20e0700d0a22e0700d8a24e0700e0a24e0700e8a24e0700f0a26e0700fca24e070104a24e070110a24e070118a22e070124a20e070130a1ee07013ca1ce070148a1ae070158a16e070168a14e070178a12e070184a0ee070198a0ce0701a8a0ae0701b8a08e0701cca06e0701e0a04e0701f0a02e070204a02e070218a00e0702309fee0702449fee0702589fce07026c9fae0702849f8e0702989f6e0702b09f4e0702c49f0e0702e09eae0702f89e2e0703189d4e0703448000000000000000000000184a31662705a69916ca585be94171381c093272b81c092273b81c092275381c092276381c092277381c093278381c094278b81c095279b81c09627a381c09827ab81c09927b381c09b27b381c09e27bb81c0a027bb81c0a327b381c0a627ab81c0aa279b81c0ae278b81c0b2277b81c0b7276381c0bc274b81c0c2272b81c0c9271381c0d22883e0624f0189394626e0189b81c0db289b81c0d728a381c0d428a381c0d028a381c0cd28a381c0ca28a381c0c728a381c0c5289b81c0c2289b81c0c0289b81c0bd289381c0bb288b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨88,96,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13431 :=
  Segment.checked (readColumns 128 0x226e0702d4a24e0702cca22e0702c4a20e0702bca20e0702b4a1ee0702aca1ce0702a4a18e0702a0a16e070298a14e070290a12e07028ca0ee070288a0ae070284a06e070280a02e07027c9fee07027c9f8e0702789f4e0702789eee0702789eae0702789e4e0702789dee0702789dae0702789d4e07027c9cee07027c9c8e0702809c0a116f2885b4a316b2905a0a61642a457aad10075381c0de27c381c0d9280b81c0d7284381c0d5287b81c0d328ab81c0d128d381c0d028fb81c0cf292381c0ce294381c0cd296381c0cc298381c0cc29a381c0cc29bb81c0cc29d381c0cc29eb81c0cc2a0381c0cc2a1b81c0cd2a2b81c0ce2a4381c0ce2a5381c0cf2a6381c0d02a6b81c0d12a7b81c0d22a8381c0d32a8b81c0d52a9381c0d62a9381c0d72a9b81c0d92a9b81c0db2a9381c0dc2a9381c0de2a8b806a0e41a7ba469aed1a5bc8692f81a33f86850519ec3466b181502445468d15222854888152218546851512105408314f2085cae0703753083379381c0d427cb81c0cf27fb81c0cd282381c0ca284381c0c8286b81c0c6288b81c0c428b381c0c328d381c0c128fb81c0bf291b81c0bd294381c0bb296b81c0b9299381c0b629bb81c0b429db81c0b22a0381c0b02a2b81c0ae2a5381c0ab2a7b81c0a92a9b81c0a62ac381c0a42ae381c0a12b0381c09f2b2381c09d2b3b81c09b2b5b81c09b2b7381c09a2b8b81c09a2ba381c09a2bb381c09a2bcb81c09a2be381c09b2bf381c09c2c0381c09d2c1381c09e2c2b81c0a02c3b81c0a22c4381c0a42c5381c0a62c6381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13213 :=
  Segment.checked (readColumns 128 0x8a381c033288b81c031286b81c030284b81c088440bce08e07021d0e2e37fb81c087438b4df2e0702d16887438b51e2e07032994b359a190c2c573b81a62b26c8ac5c8e0700ac9d6e0700ac9e2e0700ac9ece0700ac9f4e0700b09fce0700b4a04e0700b4a0ae0700b8a12e0700bca16e0700c0a1ce0700c8a20e0700cca24e0700d4a28e0700d8a2ae0700e0a2ce0700e8a2ee0700f0a30e0700f8a30e070100a30e07010ca30e070114a30e070120a2ee07012ca2ee070134a2ce070140a28e070150a26e07015ca22e07016ca1ee070178a1ae070188a16e070198a12e0701a8a10e0701bca0ce0701cca0ae0701e0a06e0701f0a04e070204a02e0702189fee07022c9fce0702409fae0702589f8e07026c9f6e0702809f2e0702989f0e0702ac9eee0702c49eae0702e09e6e0702f89dee0703189d2e070348800000000000000000000000188a71672845aa9d16da6c5c09a171b81c099272b81c098273b81c098274b81c098275b81c098276b81c099277381c09a278381c09c278b81c09d279381c09f279381c0a1279b81c0a3279b81c0a6279b81c0a9279381c0ac278b81c0b0277b81c0b4276b81c0b8275b81c0bd274381c0c3272b81c0ca271381c0d32873e4620f0188b94622e0189381c0db289b81c0d7289b81c0d428a381c0d028a381c0cd28a381c0ca28a381c0c728a381c0c428a381c0c228a381c0bf28a381c0bc28a381c0ba289b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨88,96,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13271 :=
  Segment.checked (readColumns 128 0x21ce0702e0a1ae0702d8a1ae0702d0a18e0702c8a16e0702c0a14e0702bca12e0702b4a10e0702aca0ee0702a8a0ae0702a0a08e07029ca04e070298a02e0702949fee0702909f8e07028c9f4e07028c9f0e07028c9eae0702889e6e0702889e0e0702889dae07028c9d6e07028c9d0e07028c9cae0702909c6e0702949c0a616e29c5b0a816a2a859cac1632c040001d6e0703749f0e070364a04e070358a12e070350a20e07034ca2ce070344a38e070340a42e07033ca4ae070338a54e070338a5ce070334a64e070334a6ce070334a72e070334a78e070334a7ee070334a84e070334a8ae070338a8ee07033ca94e07033ca98e070340a9ce070344a9ee070348aa2e07034caa4e070350aa8e070354aa8e07035caaae070360aaae070364aaae07036caaae070374aa8e01aa3846a6e51a8ba86a0ee1a73cc698f91a4bf868b051a0435389329cc5d408e25122c5468915221c546851512105428315020853c8114da005cae0703752883379b81c0d327d381c0ce27fb81c0cb282b81c0c9284b81c0c7287381c0c5289381c0c328bb81c0c128db81c0bf290381c0bd292381c0bb294b81c0b9297381c0b7299b81c0b529c381c0b329eb81c0b12a1381c0af2a3b81c0ad2a6381c0ab2a8b81c0a92aab81c0a72ad381c0a52af381c0a22b1381c0a02b3381c09e2b5381c09d2b6b81c09c2b8381c09c2b9b81c09b2bb381c09b2bcb81c09b2be381c09c2bf381c09c2c0b81c09d2c1b81c09e2c2b81c09f2c3b81c0a12c4b81c0a22c5b81c0a42c6b81c0a72c7b81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 13205 :=
  Segment.checked (readColumns 128 0x8a381c030288381c02f286b81c02d284b81c086430b0e08e0702190c2b37fb81c085428a8df2e0702cd6685428a91e2e07032994b359a150a29573b81a42926c8a05c8e0700a09d6e0700a09e0e0700a09eae0700a49f4e0700a49fce0700a8a04e0700a8a0ae0700aca10e0700b0a14e0700b8a1ae0700bca1ee0700c0a22e0700c8a24e0700cca28e0700d4a2ae0700dca2ae0700e4a2ce0700eca2ce0700f8a2ce070100a2ce07010ca2ce070114a2ae070120a2ae07012ca28e070138a24e070144a22e070154a1ee070160a1ce070170a18e070180a16e070190a12e0701a0a10e0701b0a0ce0701c4a0ae0701d8a08e0701e8a06e0701fca04e070210a00e0702249fee07023c9fce0702509fae0702649f8e07027c9f6e0702909f4e0702a89f0e0702c09eee0702d89e8e0702f49e0e0703189d2e070344800000000000000000000000182a8165a845a69d16ca685bc99171381c098272381c097273b81c097274b81c097275381c097276381c098277381c099277b81c09a278381c09c278b81c09e278b81c0a0279381c0a2279381c0a5279381c0a8278b81c0ab278381c0af277381c0b3276381c0b8275381c0bd274381c0c3272b81c0c9271381c0d32843f4616f31863a061ae0187381c0dd287381c0d9287b81c0d6287b81c0d3288381c0d0288381c0cd288381c0ca288381c0c7288381c0c4288381c0c2288381c0bf287b81c0bd287b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨80,96,192,224,77824,98304⟩ := (cutF 88064 (cutA 88 (cutB 208 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutB 208 (cutF 82944 b4_ok b5_ok) (cutF 82944 b6_ok b7_ok))) (cutA 88 (cutB 208 (cutF 93184 b8_ok b9_ok) (cutF 93184 b10_ok b11_ok)) (cutB 208 (cutF 93184 b12_ok b13_ok) (cutF 93184 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
