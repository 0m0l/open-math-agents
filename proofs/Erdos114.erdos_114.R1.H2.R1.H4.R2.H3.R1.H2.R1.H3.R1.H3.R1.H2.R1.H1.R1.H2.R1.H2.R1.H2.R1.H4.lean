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
def b0 : Box := ⟨80,88,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13771 :=
  Segment.checked (readColumns 128 0x8cb81c0b028c381c0ae28c381c0ac28bb81c0a928b381c0a728ab81c0a528a381c0a3289b81c0a2289381c0a0288b81c09e287b81c09d287381c09c286381c09a285381c099284381c098283381c097282381c097280b81c09627fb81c09627e381c09527d381c09527bb81c09527a381c095278b81c095277381c095275b81c095274381c096272b81c096271381c09726f25c5b2981692645929a16126c5cae05ba7c9eae07036c9fce070360a0ce070354a18e07034ca24e070340a2ee070338a38e070330a42e07032ca4ae070324a52e070320a5ae07031ca62e07031ca68e070318a6ee070318a74e070318a7ae070318a7ee07031ca84e07031ca88e070320a8ce070324a90e070328a94e07032ca96e070330a9ae070338a9ce07033ca9ee070344a9ee070348aa0e070350aa0e070358aa0e070360a9ee070368a9ee070370a9ce070378a9ae01a5b90694e91a43b868af41a13e867d0019d42066512100000000077b81c0d527ab81c0d127db81c0ce27fb81c0cc282381c0cb284381c0c9286381c0c7288381c0c628ab81c0c428cb81c0c328eb81c0c1291381c0bf293b81c0bd295b81c0bb298381c0b929ab81c0b729d381c0b529fb81c0b22a2381c0b02a4381c0ad2a6b81c0ab2a8b81c0a82ab381c0a52ad381c0a22af381c09f2b0b81c09e2b2381c09c2b3b81c09c2b5381c09b2b6b81c09b2b8381c09b2b9b81c09b2bab81c09c2bbb81c09d2bd381c09e2be381c09f2bf381c0a12c0381c0a32c1381c0a52c2381c0a72c2b81c0aa2c3b81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12948 :=
  Segment.checked (readColumns 128 0x220e0700e0a1ae0700dca10e0700d4a08e0700d09fee070229143437cb81c08a450ccde4e0702d56a89448c91d2e070375a83236c0c45c6e0700c49d6e0700c49e2e0700c49ece0700c49f6e0700c8a00e0700c8a08e0700cca0ee0700d0a16e0700d4a1ce0700d8a22e0700dca26e0700e0a2ce0700e8a30e0700eca34e0700f4a36e0700fca3ae070104a3ce07010ca3ee070114a40e07011ca40e070124a42e070130a42e07013ca40e070144a40e070150a3ee07015ca38e07016ca34e070178a30e070188a2ae070194a24e0701a4a20e0701b4a1ae0701c4a16e0701d8a10e0701e8a0ce0701f8a08e07020ca04e070220a00e0702349fce0702489f8e07025c9f4e0702709f0e0702849eee0702989eae0702b09e8e0702c89e4e0702e09e0e0702f89dae0703189d0e0703408000000000000000000000000186ad1672985aaa216e2805c09e171b81c09d272b81c09c273b81c09c274b81c09c275381c09d276381c09e276b81c09f277381c0a0278381c0a2278381c0a4278b81c0a6278b81c0a8278b81c0ab278b81c0ae278381c0b1277b81c0b5276b81c0b9275b81c0be274381c0c3273381c0c9271b81c0d12883e4626f018a39462ae018b381c0db28bb81c0d728bb81c0d328c381c0d028cb81c0cd28cb81c0c928cb81c0c628d381c0c328d381c0c028d381c0bd28d381c0bb28d381c0b828d381c0b528cb81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨80,88,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13590 :=
  Segment.checked (readColumns 128 0x22ae0702cca28e0702c4a26e0702bca26e0702b4a24e0702a8a22e0702a4a20e07029ca1ee070294a1ce07028ca1ae070288a16e070280a14e07027ca10e070278a0ce070274a08e070270a04e07026ca00e0702689fae0702689f6e0702649f0e0702649ece0702649e6e0702649e0e0702649dce0702649d6e0702649d0e0702689cae0702689c4e07026c9bc9c16d2745a89e166a7c588a015e2885cae017ab81c0db27fb81c0d8283381c0d5286b81c0d3289b81c0d128cb81c0cf28f381c0cd291381c0cc293b81c0ca295b81c0c9297b81c0c9299381c0c829b381c0c829cb81c0c829e381c0c829fb81c0c82a0b81c0c82a2381c0c92a3381c0c92a4381c0ca2a5381c0cb2a6381c0cc2a6b81c0cd2a7b81c0cf2a8381c0d02a8b81c0d22a8b81c0d32a9381c0d52a9381c0d72a9381c0d92a9381c0db2a8b81c0dc2a838069ee11a7398698eb1a53c0690f51a2bec6830119ec2466d13100000000077b81c0d527b381c0d027e381c0cd280b81c0cb282b81c0c9284b81c0c7287381c0c6289381c0c428b381c0c228d381c0c128fb81c0bf291b81c0bd294381c0bc296b81c0ba299381c0b829bb81c0b629e381c0b42a0b81c0b22a3381c0b02a5381c0ae2a7b81c0ab2aa381c0a92ac381c0a62ae381c0a42b0381c0a12b1b81c0a02b3b81c09f2b5381c09e2b6b81c09d2b8381c09d2b9381c09d2bab81c09d2bc381c09d2bd381c09e2beb81c09f2bfb81c0a02c0b81c0a12c1b81c0a32c2b81c0a52c3381c0a72c4381c0aa2c5381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12925 :=
  Segment.checked (readColumns 128 0x220e0700d4a1ae0700d0a10e0700cca08e070225123237fb81c089448c4df2e0702d16888440c11e4e0702d16888440bd1d2e070375a82f36c0b85c6e0700b89d4e0700b89e0e0700b89ece0700b89f6e0700bc9fee0700bca06e0700c0a0ee0700c4a14e0700c8a1ae0700cca20e0700d0a24e0700d4a28e0700dca2ee0700e0a30e0700e8a34e0700f0a36e0700f8a38e070100a3ae070108a3ce070110a3ce07011ca3ce070124a3ce070130a3ae07013ca3ae070148a36e070154a32e070160a2ee07016ca2ae07017ca26e07018ca20e07019ca1ce0701aca18e0701bca14e0701cca10e0701e0a0ce0701f0a08e070204a04e070218a00e07022c9fce0702409fae0702549f6e0702689f4e07027c9f0e0702949eee0702ac9eae0702c09e6e0702dc9e2e0702f49dce0703149d2e07033c8000000000000000000000000182ad1662945a8a116d27c5be9d171381c09c272381c09b273381c09b274381c09b275381c09c275b81c09d276381c09e277381c09f277b81c0a1277b81c0a2278381c0a5278381c0a7278381c0aa278381c0ad277b81c0b0277381c0b4276381c0b8275381c0bd274381c0c3272b81c0c9271b81c0d12853f461cf21883a0622e0188b81c0dc289381c0d9289b81c0d528a381c0d228a381c0cf28ab81c0cc28ab81c0c828ab81c0c628b381c0c328b381c0c028b381c0bd28b381c0ba28ab81c0b828ab81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨80,88,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14046 :=
  Segment.checked (readColumns 128 0x8b381c0b328ab81c0b028ab81c0ae28a381c0ac28a381c0a9289b81c0a7289381c0a5288b81c0a3288381c0a1287b81c0a0287381c09e286381c09d285b81c09b284b81c09a283b81c099283381c098282381c097281381c09627fb81c09527eb81c09427db81c09427c381c09427ab81c094279381c093277b81c093276381c093274b81c094273381c094271b81c0942702505b69516a2585969616225c5cae05d2649eae07036d5e9e37f381c0d8283381c0d5286b81c0d2289b81c0cf28c381c0cd28eb81c0ca291381c0c8293381c0c6295b81c0c5297381c0c3299381c0c229b381c0c229cb81c0c129e381c0c129fb81c0c12a0b81c0c12a2381c0c22a3381c0c22a4b81c0c32a5b81c0c42a6381c0c52a7381c0c72a8381c0c82a8b81c0c92a9381c0cb2a9b81c0cd2a9b81c0cf2aa381c0d12aa381c0d32aa381c0d52a9b81c0d72a9b81c0d92a9381c0dc2a8b81c0de2a838069ee51a6ba4696ee1a43d068afa1a140067b0719bc406571f100000077381c0d427a381c0d027cb81c0cd27eb81c0ca280b81c0c9282b81c0c7284b81c0c6286b81c0c5288b81c0c428ab81c0c228cb81c0c128eb81c0c0291381c0be293381c0bd295b81c0bb298381c0ba29ab81c0b829d381c0b629fb81c0b42a2b81c0b22a4b81c0b02a7381c0ae2a9b81c0ac2abb81c0a92adb81c0a72afb81c0a52b1381c0a42b2b81c0a22b4381c0a12b5b81c0a12b7381c0a02b8381c0a02b9b81c0a02bb381c0a12bc381c0a12bd381c0a22be381c0a42bf381c0a52c0381c0a72c1381c0a92c2381c0ab2c2b81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12683 :=
  Segment.checked (readColumns 128 0x21ee0700e4a16e0700e0a10e0700dca06e07022d163637f381c08b458d4df2e0702291434379381c0b55aa291433474b81c0dd6a0c8db032171b81c032275381c032278381c03227b381c03227db81c03227fb81c032281b81c033283b81c034285b81c034287381c035289381c03728a381c03828bb81c03928cb81c03b28db81c03c28eb81c03e28fb81c040290381c042291381c044291b81c046292381c049292381c04b292b81c04e292b81c050292b81c053292381c056291381c059290381c05d28eb81c06028db81c06428c381c06828ab81c06c289381c070287b81c074286381c078284b81c07d283b81c081282381c086281381c08b27fb81c09027eb81c09527db81c09a27cb81c09f27bb81c0a527ab81c0aa279b81c0b0278b81c0b7277b81c0bd276381c0c5274381c0d029648865b1b195c6465317193c5864915190458400000000000000000000194ad169aa05b2a616fa905c4e07028c9c6e0702889cae0702889cce0702889d0e07028c9d2e0702909d4e0702949d6e07029c9d8e0702a49d8e0702ac9d8e0702b49d8e0702c09d8e0702cc9d6e0702dc9d4e0702ec9d2e0702fc9cee0703109cae0703289c4e0703488214f31863a461ae1187b81c0dd288381c0d9288b81c0d6289381c0d3289b81c0cf28a381c0cc28a381c0c928ab81c0c628ab81c0c328b381c0c028b381c0bd28b381c0ba28b381c0b828b381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨80,88,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13878 :=
  Segment.checked (readColumns 128 0x222e0702d8a22e0702cca20e0702c4a20e0702bca1ee0702b4a1ee0702aca1ce0702a4a1ae07029ca18e070294a16e07028ca14e070288a10e070280a0ee07027ca0ae070278a06e070270a04e07026ca00e0702689fce0702689f8e0702649f2e0702609eee0702609e8e0702609e4e0702609dee07025c9d8e0702609d2e0702609cce0702609c6e0702609c09916e2645ae9a167a6c58e9b15fa705cae05aa809eae07036c9fee07035ca0ee070354a1ce070348a28e070340a32e070334a3ee07032ca46e070324a50e070320a58e070318a60e070314a68e070310a6ee070310a76e07030ca7ce07030ca82e07030ca86e07030ca8ce070310a90e070310a96e070314a9ae070318a9ee07031caa0e070320aa4e070324aa6e07032caa8e070330aaae070338aaae070340aace070348aace070350aace070358aace070360aaae070368aa8e070370aa8e01a93886a2e71a7bac69af01a5bd8690fb1a24086810919d44865f1f100000077b81c0d327ab81c0ce27d381c0cb27fb81c0c9281b81c0c7283b81c0c5285381c0c4287381c0c3289381c0c228b381c0c028d381c0bf28fb81c0be291b81c0bc294381c0bb296b81c0ba299381c0b829bb81c0b729e381c0b52a0b81c0b32a3b81c0b22a6381c0b02a8381c0ae2aab81c0ac2acb81c0aa2aeb81c0a82b0b81c0a62b2381c0a52b4381c0a42b5b81c0a32b7381c0a22b8381c0a22b9b81c0a22bb381c0a22bc381c0a22bdb81c0a32beb81c0a32bfb81c0a42c0b81c0a62c1b81c0a72c2b81c0a92c3b81c0ac2c4381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12549 :=
  Segment.checked (readColumns 128 0x87b81c036285b81c035284381c034281b81c08a450ccdfce070225123237cb81c0b55aa251231479381c0ca652d16888440c15d2e070375a62f36c0bc5c6e0700bc9d4e0700bc9e0e0700bc9eae0700bc9f4e0700bc9fee0700bca06e0700c0a0ee0700c4a14e0700c8a1ce0700c8a22e0700d0a26e0700d4a2ce0700d8a30e0700e0a34e0700e4a38e0700eca3ae0700f4a3ee0700fca40e070104a42e07010ca42e070118a44e070120a44e07012ca44e070138a42e070140a40e070150a3ce07015ca38e070168a34e070178a2ee070188a2ae070194a24e0701a4a20e0701b4a1ae0701c8a16e0701d8a10e0701eca0ce0701fca08e070210a04e070224a00e0702389fce07024c9f8e0702609f4e0702789f0e07028c9eee0702a49eae0702bc9e6e0702d49e0e0702f09dae0703149d0e07033c8000000000000000000000000000192ac16929c5b0a416f2885c0a1171b81c0a1272b81c0a1273381c0a1273b81c0a2274381c0a3274b81c0a4275381c0a5275b81c0a7275b81c0aa276381c0ac276381c0af275b81c0b2275b81c0b6275381c0ba274381c0be273b81c0c4272b81c0ca271381c0d220823e060cee184390614e0185b81c0db286381c0d8286b81c0d5287381c0d2287b81c0cf288381c0cc288381c0c9288b81c0c6288b81c0c3288b81c0c0289381c0bd289381c0bb288b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨88,96,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13848 :=
  Segment.checked (readColumns 128 0x230e0702c8a30e0702bca2ee0702b4a2ce0702aca2ce0702a4a2ae07029ca28e070294a26e07028ca24e070284a22e07027ca20e070278a1ce070270a18e07026ca16e070264a12e070260a0ee07025ca0ae070258a06e070254a02e0702549fce0702549f6e0702509f2e0702509ece0702509e6e0702509e0e0702509dae0702509d4e0702509cee0702509c8e0702549c09516ea585b09716826058e991602685d4e0703796a9e37bb81c0da280381c0d7283b81c0d4287381c0d228a381c0d028cb81c0cd28f381c0cb291b81c0ca293b81c0c8295b81c0c7297b81c0c6299381c0c529b381c0c529cb81c0c529e381c0c529f381c0c52a0b81c0c52a2381c0c62a3381c0c72a4381c0c72a5381c0c82a6381c0ca2a6b81c0cb2a7b81c0cc2a8381c0ce2a8b81c0cf2a8b81c0d12a9381c0d32a9381c0d52a9381c0d72a9381c0d92a8b81c0da2a8381c0dd2a7b8069ce21a6b98696eb1a4bc068cf61a1bf067f0219d428667151000000072b81c0dd278381c0d427b381c0d027db81c0ce27fb81c0cc282381c0ca284381c0c8286381c0c7288381c0c528a381c0c428c381c0c228e381c0c1290b81c0bf292b81c0bd295381c0bb297b81c0b929a381c0b729cb81c0b529f381c0b22a1b81c0b02a4381c0ad2a6381c0ab2a8b81c0a82aab81c0a52acb81c0a22aeb81c0a02b0b81c09e2b2381c09d2b3b81c09c2b5381c09b2b6b81c09b2b7b81c09b2b9381c09c2bab81c09c2bbb81c09d2bcb81c09e2bdb81c09f2bf381c0a12c0381c0a32c0b81c0a52c1b81c0a72c2b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12897 :=
  Segment.checked (readColumns 128 0x89b81c03a288381c038286381c037284381c036281b81c08b458d4dfce070229143437c381c0b55aa291433478b81c0cb65ad56a8a450cd5cee0698c89b432172b81c031275b81c031278b81c03127b381c03227db81c032280381c032282381c033284381c034285b81c035287381c036288b81c037289b81c03828b381c03a28c381c03b28d381c03d28e381c03f28eb81c04128f381c04328fb81c045290381c047290b81c04a290b81c04c290b81c04f290b81c051290381c05428fb81c05728eb81c05b28db81c05e28c381c06228ab81c065289b81c069288381c06d286b81c071285b81c076284381c07a283381c07f282381c083281381c08827fb81c08d27eb81c09227e381c09727d381c09c27c381c0a127b381c0a727ab81c0ac279b81c0b2278b81c0b9277b81c0bf276381c0c8273b81c0d220000000000000000000000000062abc5a0a816ba945baa21702845c6e0702809cae07027c9cee07027c9d2e0702809d6e0702809d8e0702849dae0702889dce0702909dee0702989e0e0702a09e0e0702a89e0e0702b49e0e0702c09dee0702cc9dce0702dc9d8e0702ec9d4e0703009d0e0703149cae07032c9c4e070350a1ef61893b8626e3189b81c0de28a381c0da28ab81c0d628b381c0d228bb81c0cf28bb81c0cc28c381c0c828c381c0c528c381c0c228cb81c0bf28cb81c0bc28cb81c0ba28cb81c0b728cb81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨88,96,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13669 :=
  Segment.checked (readColumns 128 0x228e0702d4a26e0702c8a26e0702c0a24e0702b8a24e0702b0a22e0702a8a20e0702a0a1ee070298a1ce070290a1ae070288a16e070284a14e07027ca10e070278a0ee070274a0ae070270a06e07026ca02e0702689fee0702649fae0702649f4e0702609f0e0702609eae0702609e4e0702609e0e0702609dae0702609d4e0702609cee0702649c8e0702649c09a16ea685b29b169a705969d16127c576a0175381c0de27bb81c0da280b81c0d7284381c0d4287b81c0d228ab81c0d028d381c0ce28fb81c0cc292381c0cb294381c0ca296381c0c8298381c0c829a381c0c729bb81c0c729d381c0c629f381c0c62a0381c0c72a1b81c0c72a3381c0c72a4381c0c82a5381c0c92a6381c0ca2a7381c0cb2a8381c0cc2a8b81c0cd2a9381c0cf2a9b81c0d02aa381c0d22aa381c0d42aa381c0d62aa381c0d72aa381c0d92aa381c0db2a9b81c0dd2a93806a2e31a7ba069cec1a63c8692f71a33f46850419f42c66d151000000072b81c0dd278b81c0d327bb81c0cf27e381c0cc280b81c0ca282b81c0c8284b81c0c7286b81c0c5288b81c0c428ab81c0c228cb81c0c128f381c0bf291381c0bd293b81c0bb296381c0ba298b81c0b829b381c0b629db81c0b42a0381c0b22a2b81c0b02a5381c0ae2a7381c0ab2a9b81c0a92abb81c0a62adb81c0a42afb81c0a22b1b81c0a02b3381c09f2b4b81c09e2b6381c09d2b7b81c09d2b9381c09d2bab81c09d2bbb81c09e2bd381c09e2be381c09f2bf381c0a02c0381c0a22c1381c0a32c2381c0a52c3381c0a82c4381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12882 :=
  Segment.checked (readColumns 128 0x226e0700dca20e0700d4a18e0700d0a10e0700cca06e070225123237f381c089448c4df0e0702d16888440c11e2e07032994b45a2211030573b81a62f26c8bc5c8e0700b89d6e0700b89e2e0700b89ece0700bc9f6e0700bc9fee0700bca06e0700c0a0ee0700c4a14e0700c8a1ae0700cca20e0700d0a24e0700d4a2ae0700dca2ee0700e4a32e0700e8a34e0700f0a36e0700f8a3ae070100a3ae070108a3ce070110a3ce07011ca3ce070124a3ce070130a3ce07013ca3ae070148a38e070154a34e070160a30e070170a2ae07017ca26e07018ca22e07019ca1ce0701aca18e0701bca14e0701d0a10e0701e0a0ce0701f4a08e070204a04e070218a00e07022c9fce0702409f8e0702549f6e0702689f2e0702809f0e0702949ece0702ac9e8e0702c49e6e0702dc9e0e0702f89dae07031c9cee07034880000000000000000000000000184af1672a05aaa416da845c0a0171b81c09f272b81c09e273b81c09e274381c09f275381c09f275b81c0a0276381c0a1276b81c0a3277381c0a5277b81c0a7277b81c0a9277b81c0ac277b81c0af277381c0b2276b81c0b6275b81c0ba274b81c0bf273b81c0c4272b81c0cb271381c0d32853e461af018739861ee0188381c0db288b81c0d8289381c0d4289381c0d1289b81c0ce28a381c0cb28a381c0c728a381c0c528a381c0c228ab81c0bf28ab81c0bc28a381c0ba28a381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨88,96,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14087 :=
  Segment.checked (readColumns 128 0x22ae0702d0a28e0702c8a28e0702c0a26e0702b4a26e0702aca24e0702a4a24e07029ca22e070294a20e07028ca1ee070284a1ce07027ca18e070278a16e070270a12e07026ca10e070264a0ce070260a08e07025ca04e070258a00e0702549fce0702509f8e0702509f4e07024c9eee07024c9e8e0702489e2e0702489dee0702489d8e0702489d2e0702489cae07024c9c4e07024c9be9316ca505a494164a5458496175381c0de5c260deee0703695a9d380381c0d7284381c0d4287b81c0d128a381c0ce28d381c0cc28fb81c0c9292381c0c7294381c0c5296381c0c4298381c0c229a381c0c129bb81c0c029d381c0c029eb81c0c02a0381c0c02a1b81c0c02a3381c0c02a4381c0c12a5381c0c22a6381c0c32a7381c0c42a8381c0c52a9381c0c62a9b81c0c82aa381c0ca2aab81c0cc2aab81c0ce2ab381c0d02ab381c0d22ab381c0d42ab381c0d62aab81c0d82aab81c0da2aa381c0dc2a9b806a4e21a839c69cec1a63c4692f61a33f06870319f4286711310000072381c0dc277b81c0d327ab81c0cf27cb81c0cc27eb81c0ca280b81c0c8282b81c0c7284381c0c5286381c0c4288381c0c3289b81c0c228bb81c0c128db81c0bf290381c0be292b81c0bc294b81c0bb297381c0ba29a381c0b829cb81c0b629f381c0b42a1b81c0b22a4381c0b02a6b81c0ae2a9381c0ac2ab381c0a92ad381c0a72af381c0a62b0b81c0a42b2381c0a32b3b81c0a22b5381c0a12b6b81c0a12b8381c0a12b9381c0a12bab81c0a12bbb81c0a22bd381c0a32be381c0a42bf381c0a62c0381c0a72c1381c0a92c1b81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12738 :=
  Segment.checked (readColumns 128 0x224e0700eca1ce0700e8a16e0700e0a0ee0700dca04e07022d163637eb81c08b458d4df0e0702d56a8a450d11e2e07032d96b55aa291434573b81a63326d0c85c8e0700c89d6e0700c89e2e0700c89ece0700c89f6e0700c89fee0700cca06e0700cca0ee0700d0a16e0700d4a1ce0700d8a24e0700dca2ae0700e0a2ee0700e4a32e0700eca38e0700f4a3ce0700f8a3ee070100a42e070108a44e070110a46e070118a48e070124a4ae07012ca4ae070138a4ae070140a4ae07014ca48e070158a44e070168a40e070174a3ce070180a36e070190a30e0701a0a2ae0701b0a24e0701c0a1ee0701d0a18e0701e0a12e0701f4a0ee070208a08e070218a04e07022c9fee0702409fae0702549f6e0702689f2e0702809eee0702949eae0702ac9e6e0702c49e2e0702e09dce0702fc9d6e07031c9cce070348a611c19845c65d1519644c6551119444064b1019144063d11100000000000000000000662c05a8ab16daa05c0a7171381c0a6272381c0a5272b81c0a5273b81c0a6274381c0a6274b81c0a8275381c0a9275b81c0ab275b81c0ad275b81c0af275b81c0b2275b81c0b5275381c0b8274b81c0bc274381c0c1273381c0c6272381c0cc271381c0d4281bf4612f118539c618e0186b81c0dc287381c0d9287b81c0d5288381c0d2288b81c0ce289381c0cb289b81c0c8289b81c0c528a381c0c228a381c0bf28a381c0bc28ab81c0ba28ab81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨88,96,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13927 :=
  Segment.checked (readColumns 128 0x88381c0b7288381c0b5287b81c0b3287b81c0b0287381c0ae287381c0ac286b81c0aa286b81c0a8286381c0a6285b81c0a4285381c0a3284381c0a1283b81c0a0282b81c09e282381c09d281381c09c280381c09b27f381c09a27e381c09927d381c09827c381c09727b381c097279b81c097278b81c096277381c096275b81c096274381c097272b81c097271381c09726fa5c5b69816aa6459a99162a6857c9b175381c0de59280df0e070368a02e07035ca12e070350a20e070344a2ce07033ca36e070330a40e070328a4ae070320a52e07031ca5ce070314a64e070310a6ae07030ca72e070308a78e070308a7ee070308a84e070308a8ae070308a90e070308a94e07030ca98e070310a9ce070310aa0e070314aa4e07031caa8e070320aaae070324aace07032caaee070334ab0e07033cab0e070344ab0e07034cab0e070354ab0e07035cab0e070364aaee07036caace070374aaae01aa3906a4e81a8bb469cf21a63e0692fe1a2c106830c19d45465b241000072b81c0dc278381c0d227b381c0cd27db81c0ca27fb81c0c8281381c0c6283381c0c5285381c0c3286b81c0c2288b81c0c128ab81c0c028cb81c0bf28eb81c0bd291381c0bc293381c0bb295b81c0b9298381c0b829ab81c0b729db81c0b52a0381c0b32a2b81c0b22a5b81c0b02a7b81c0ae2aa381c0ac2ac381c0aa2aeb81c0a82b0381c0a72b2381c0a52b3b81c0a42b5381c0a32b6b81c0a32b8381c0a22b9b81c0a22bab81c0a22bc381c0a22bd381c0a32be381c0a42bfb81c0a52c0b81c0a62c1b81c0a82c2381c0aa2c3381c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12514 :=
  Segment.checked (readColumns 128 0x88b81c038287381c037285b81c035283b81c08a450d0e04e070229143337eb81c089448c8df0e0702d56a89448c51e2e07032d96b55aa251231573b81a63026c8c05c8e0700bc9d6e0700bc9e0e0700bc9eae0700bc9f4e0700bc9fee0700c0a06e0700c0a0ce0700c4a14e0700c8a1ae0700cca22e0700d0a28e0700d4a2ce0700dca30e0700e0a34e0700e8a38e0700eca3ce0700f4a3ee0700fca40e070104a42e070110a44e070118a44e070124a44e07012ca44e070138a44e070144a42e070150a3ee07015ca38e07016ca34e070178a30e070188a2ae070198a24e0701a8a20e0701b8a1ae0701c8a16e0701d8a10e0701eca0ce070200a08e070210a04e070224a00e0702389fce07024c9f8e0702649f4e0702789f0e0702909ece0702a89e8e0702c09e4e0702d89e0e0702f89d8e0703189cee07034880000000000000000000000000000196af169aa85b4a716fa945c4e0702909c6e0702909cae0702909cce0702909cee0702949d0e0702989d2e0702a09d4e0702a89d4e0702b09d6e0702b89d6e0702c49d4e0702d09d4e0702e09d2e0702f09d0e0703009cce0703149c8e0703309c4e0703508204f6182bac60ee2184381c0de285381c0db285b81c0d7286381c0d4286b81c0d1287381c0ce287381c0cb287b81c0c8287b81c0c5288381c0c2288381c0bf288381c0bc288381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨80,88,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13414 :=
  Segment.checked (readColumns 128 0x88381c0b6288381c0b4287b81c0b2287381c0b0287381c0ae286b81c0ac286381c0aa285b81c0a8285381c0a7284381c0a5283b81c0a4282b81c0a3282381c0a1281381c0a0280381c09f27f381c09f27e381c09e27cb81c09e27bb81c09e27a381c09d279381c09d277b81c09d276381c09e275381c09e273b81c09e272381c09f27027c5bca016d2845aaa216729058ca615e2a441cae017b381c0da27fb81c0d7283b81c0d5287381c0d328a381c0d128d381c0cf28fb81c0ce292381c0cc294381c0cb296381c0cb298381c0ca29a381c0c929bb81c0c929db81c0c929f381c0c92a0381c0c92a1b81c0c92a3381c0ca2a4381c0cb2a5381c0cb2a6381c0cc2a7381c0cd2a8381c0ce2a8b81c0d02a9381c0d12a9b81c0d22aa381c0d42aa381c0d62aa381c0d72aa381c0d92aa381c0db2a9b81c0dd2a9b806a4e31a839c69eec1a6bc4694f61a43f0689021a042867313100000000078381c0d427bb81c0cf27eb81c0cc281381c0c9283381c0c7285b81c0c6287b81c0c4289b81c0c228bb81c0c128e381c0bf290381c0bd292b81c0bc295381c0ba297b81c0b8299b81c0b729c381c0b529eb81c0b32a1381c0b12a3b81c0af2a6381c0ad2a8b81c0ab2ab381c0a92ad381c0a72af381c0a52b1381c0a32b3381c0a12b4b81c0a02b6381c0a02b7b81c09f2b9381c09e2bab81c09e2bc381c09e2bd381c09f2beb81c09f2bfb81c0a02c0b81c0a12c2381c0a22c3381c0a42c4381c0a62c4b81c0a82c5b81c0aa2c6b81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12894 :=
  Segment.checked (readColumns 128 0x88381c032286381c031284381c030282381c088440bcdfee07021d0e2e37cb81c0b45a21d0e2d479381c0ca652cd6686430b15d2e070375a62c36c0ac5c6e0700ac9d4e0700ac9e0e0700ac9eae0700ac9f4e0700b09fee0700b0a06e0700b4a0ce0700b8a12e0700bca18e0700c0a1ee0700c4a22e0700c8a26e0700d0a2ae0700d4a2ee0700dca30e0700e4a32e0700eca34e0700f4a36e0700fca36e070108a38e070110a36e07011ca36e070124a36e070130a34e07013ca32e070148a2ee070158a2ae070164a26e070174a22e070184a1ee070190a1ae0701a4a16e0701b4a12e0701c4a0ee0701d8a0ce0701e8a08e0701fca04e070210a02e0702249fee0702389fce07024c9f8e0702649f6e0702789f4e0702909f0e0702a49eee0702bc9eae0702d49e4e0702f09dee0703109d4e07033c800000000000000000000000017cad1652905a4a016c2785bc9c17026c5c8e0702689cce0702689cee0702689d2e07026c9d4e07026c9d8e0702709dae0702789dce07027c9dce0702849dee0702909dee0702989dee0702a49dee0702b09dce0702c09dae0702cc9d6e0702e09d4e0702f49d0e0703089cae0703249c6e0703448212f61853b0618e3186b81c0de287381c0db287b81c0d7287b81c0d4288381c0d1288381c0ce288b81c0cb288b81c0c8288b81c0c5288b81c0c3288b81c0c0288b81c0bd288b81c0bb288b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨80,88,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13704 :=
  Segment.checked (readColumns 128 0x21ae0702e4a18e0702dca18e0702d0a16e0702c8a16e0702c0a14e0702b8a12e0702b0a10e0702a8a10e0702a0a0ce07029ca0ae070294a08e070290a04e07028ca02e0702849fee0702809fae07027c9f6e0702789f4e0702789eee0702749eae0702709e6e0702709e0e0702709dce0702709d6e0702709d0e0702709cae0702709c6e0702749c09d16e2785ae9f168a7c594a1160a88572a41733805ece070368a00e07035ca10e070350a1ee070348a2ae070340a36e070338a40e070330a4ae070328a52e070324a5ae070320a62e07031ca6ae070318a72e070314a78e070314a7ee070314a84e070314a8ae070314a90e070314a94e070318a98e070318a9ee07031caa2e070320aa4e070324aa8e070328aaae070330aace070334aaee07033cab0e070344ab0e07034cab0e070354ab0e07035cab0e070364aaee07036caaee070374aace01aab906a6e81a93b46a0f21a6bdc694fd1a3c0c6870b19ec4c66720100000078381c0d327b381c0cd27db81c0ca280381c0c7282381c0c5284381c0c4286381c0c2288381c0c128a381c0bf28c381c0be28e381c0bd290381c0bc292b81c0ba295381c0b9297381c0b8299b81c0b729cb81c0b529f381c0b42a1b81c0b22a4b81c0b12a7381c0af2a9381c0ae2abb81c0ac2ae381c0aa2b0381c0a82b1b81c0a72b3b81c0a62b5381c0a52b6b81c0a42b8381c0a42b9b81c0a32bb381c0a32bc381c0a32bdb81c0a32beb81c0a42c0381c0a42c1381c0a52c2381c0a72c3381c0a82c4381c0aa2c5381c0ac2c5b81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12519 :=
  Segment.checked (readColumns 128 0x21ee0700cca16e0700c8a0ee0700c4a06e070221103037f381c088440bcdf2e0702d16887438b91e4e07032994b45a21d0e2d574b81c0dd698b4db02c171b81c02c275381c02c278381c02c27ab81c02c27d381c02c27f381c02d281381c02d283381c02e285381c02f286b81c030288381c031289b81c03228ab81c03328bb81c03528cb81c03728d381c03828e381c03a28eb81c03c28f381c03e28f381c04128fb81c04328fb81c04628fb81c04828fb81c04b28f381c04e28eb81c05128db81c05428cb81c05828bb81c05b28ab81c05f289b81c063288b81c067287381c06b286381c070285381c074284381c079283381c07d282381c082281381c087280b81c08c27fb81c09127eb81c09727db81c09c27d381c0a227c381c0a827b381c0ae27a381c0b4279381c0bb277381c0c4274b81c0cf20000000000000000000000000000642ac5a0a616ba8c5baa11702805c4e07027c9c8e07027c9cce0702809cee0702809d0e0702849d2e07028c9d4e0702909d4e0702989d6e0702a49d6e0702ac9d6e0702b89d6e0702c49d4e0702d49d2e0702e49d0e0702f89cce07030c9cae0703249c4e070344801f8f71813a0608e1183381c0de283b81c0db284b81c0d7285381c0d4285381c0d1285b81c0ce286381c0cb286381c0c9286381c0c6286b81c0c3286b81c0c0286b81c0be286b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨80,88,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13214 :=
  Segment.checked (readColumns 128 0x86381c0ba285b81c0b7285381c0b5285381c0b3284b81c0b1284381c0b0283b81c0ae283381c0ac282b81c0aa282381c0a9281381c0a8280b81c0a727fb81c0a627eb81c0a427e381c0a427cb81c0a327bb81c0a327ab81c0a2279381c0a2278381c0a2276b81c0a2275b81c0a2274381c0a3272b81c0a3271381c0a42702905b8a516c2985a8a81672a858cad1000733805ece070368a00e07035ca10e070354a1ee07034ca2ae070344a36e070340a40e070338a4ae070334a52e070330a5ce07032ca64e07032ca6ae070328a72e070328a78e070328a7ee070328a84e070328a8ae07032ca90e07032ca94e070330a98e070330a9ce070334aa0e070338aa4e07033caa6e070340aa8e070348aaae07034caace070354aace070358aaee070360aaee070368aace070370aace070378aaae01aa3906a6e91a8bb469ef21a6bdc694fd1a3c106870b19ec506632310000000078b81c0d327c381c0ce27f381c0cb281b81c0c8283b81c0c6286381c0c4288381c0c228a381c0c028cb81c0bf28eb81c0bd291381c0bc293381c0ba295b81c0b8298381c0b729ab81c0b529d381c0b429fb81c0b22a2381c0b02a4b81c0af2a7381c0ad2a9b81c0ab2ac381c0a92ae381c0a72b0381c0a62b2381c0a42b4381c0a32b5b81c0a22b7b81c0a12b9381c0a02bab81c0a02bc381c0a02bd381c0a02beb81c0a02c0381c0a02c1381c0a12c2381c0a22c3381c0a32c4381c0a52c5381c0a62c6381c0a82c7381c0aa2c7b81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 12871 :=
  Segment.checked (readColumns 128 0x88381c02f286381c02e284381c02d282381c086430b0dfee0702190c2b37cb81c0b359a150a2a479b81c0ca652cd6685428a55d2e070375a62936c0a05c6e0700a09d4e0700a09e0e0700a09eae0700a09f4e0700a49fce0700a4a04e0700a8a0ae0700aca12e0700b0a16e0700b4a1ce0700b8a20e0700bca24e0700c4a28e0700cca2ce0700d0a2ee0700d8a30e0700e0a32e0700e8a32e0700f4a32e0700fca32e070104a32e070110a32e07011ca30e070124a30e070130a2ce070140a2ae07014ca26e07015ca22e070168a20e070178a1ce070188a18e070198a16e0701aca12e0701bca0ee0701d0a0ce0701e0a08e0701f4a06e070208a04e07021ca00e0702309fee0702489fce07025c9fae0702709f6e0702889f4e0702a09f0e0702b89ece0702d09e8e0702ec9e0e0703109d6e0703388000000000000000000000000176ad16428c5a09f16ba705b89b1702685c6e0702649cae0702649cee0702649d0e0702649d4e0702689d6e07026c9d8e0702749dae0702789dce0702809dce07028c9dce0702949dce0702a09dce0702ac9dae0702bc9d8e0702cc9d6e0702dc9d2e0702f09cee0703049cae0703209c6e07034480208f2183398610e0184b81c0dd285381c0da285b81c0d7285b81c0d4286381c0d1286381c0ce286381c0cb286b81c0c8286b81c0c6286b81c0c3286381c0c1286381c0be286381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨80,84,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 14090 :=
  Segment.checked (readColumns 128 0x214e0702eca12e0702e4a12e0702dca10e0702d4a0ee0702cca0ce0702c4a0ce0702bca0ae0702b4a08e0702b0a04e0702a8a02e0702a4a00e07029c9fce0702989fae0702949f6e0702909f4e07028c9f0e0702889ece0702849e8e0702809e4e0702809e0e07027c9dae07027c9d6e07027c9d2e07027c9cce07027c9c8e07027c9c09f16f27c5b6a016ba845a4a1166a8858aa315ea945dee07036c9f6e070358a08e07034ca18e070344a26e07033ca32e070334a3ce07032ca46e070324a50e070320a5ae070318a62e070314a6ae070314a72e070310a78e070310a7ee07030ca84e07030ca8ae070310a90e070310a96e070310a9ae070314a9ee070318aa2e07031caa6e070320aaae070324aace070328ab0e070330ab2e070334ab4e07033cab4e070344ab6e07034cab6e070354ab6e07035cab4e070364ab4e07036cab2e070378ab0e11abb946ace91aa3b86a4f31a83e069afe1a541068b0b1a044c66f1f10000075381c0d727a381c0ce27db81c0c9280381c0c6282381c0c3284b81c0c1286b81c0bf288b81c0be28ab81c0bd28cb81c0bb28eb81c0ba290b81c0b9293381c0b7295b81c0b6298381c0b529ab81c0b429d381c0b329fb81c0b12a2381c0b02a5381c0ae2a7b81c0ad2a9b81c0ac2ac381c0aa2ae381c0a82b0b81c0a72b2b81c0a52b4381c0a42b5b81c0a32b7b81c0a22b9381c0a12bab81c0a12bc381c0a02bd381c0a02beb81c0a02bfb81c0a02c1381c0a12c2381c0a22c3381c0a32c4381c0a42c5381c0a62c6381c0a82c7381c0aa2c7b81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13006 :=
  Segment.checked (readColumns 128 0x220e0700bca1ae0700b8a12e0700b4a0ae0702190c2c380381c086430acdf4e0702cd6685428a91e6e0702cd6685428a91d4e070371ac2936e8a45cee0700a09dae0700a09e6e0700a09f0e0700a49fae0700a4a02e0700a4a0ae0700a8a12e0700aca18e0700aca20e0700b0a24e0700b8a2ae0700bca2ee0700c0a32e0700c8a36e0700d0a38e0700d4a3ce0700dca3ee0700e4a3ee0700f0a40e0700f8a40e070100a40e07010ca40e070118a3ee070120a3ee07012ca3ae070138a38e070148a34e070154a30e070164a2ce070174a28e070180a24e070194a20e0701a4a1ce0701b4a1ae0701c4a16e0701d8a12e0701eca0ee070200a0ce070214a08e070228a04e07023ca02e0702549fee0702689fae0702809f8e0702989f4e0702b09f0e0702cc9eae0702e89e4e07030c9d8e07033880000000000000000000000000018ca7167a885aa9f16da785c09c171381c09c272381c09c273381c09c273b81c09c274b81c09d275381c09f275b81c0a0276381c0a2276381c0a4276b81c0a6276b81c0a9276b81c0ac276381c0b0276381c0b3275b81c0b8275381c0bc274381c0c2273381c0c8272381c0d12080bc8608e9182b8c60ce0183b81c0dc284381c0d9284b81c0d7284b81c0d4285381c0d1285381c0ce285b81c0cc285b81c0c9285b81c0c7285b81c0c4285b81c0c2285381c0bf285381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨84,88,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 14108 :=
  Segment.checked (readColumns 128 0x212e0702eca12e0702e4a10e0702dca10e0702d4a0ee0702cca0ce0702c4a0ae0702bca08e0702b8a06e0702b0a04e0702a8a02e0702a4a00e0702a09fce0702989fae0702949f6e0702909f4e07028c9f0e0702889ece0702849e8e0702809e6e07027c9e0e07027c9dce07027c9d8e0702789d2e0702789cee0702789c8e0702789c4e0702789be9f16e27c5b0a016a28059ea1164288580a3173381c0de5aaa0deee070360a02e070350a12e070348a20e07033ca2ce070334a38e07032ca44e070328a4ee070320a56e07031ca60e070314a68e070310a6ee070310a76e07030ca7ee07030ca84e07030ca8ae07030ca90e07030ca94e070310a9ae070310a9ee070314aa2e070318aa6e07031caaae070320aaee070324ab0e070328ab2e070330ab4e070338ab6e07033cab6e070344ab8e07034cab8e070354ab8e07035cab6e070368ab6e070370ab4e070378ab2e21ac3986aeea1aabbc6a6f41a83e469cff1a541468d0c1a045066f2010000078b81c0d127c381c0cb27f381c0c7281381c0c4283b81c0c2285b81c0c0287b81c0be289b81c0bd28bb81c0bc28db81c0ba28fb81c0b9291b81c0b8294381c0b7296381c0b5298b81c0b429b381c0b329e381c0b22a0b81c0b02a3381c0af2a6381c0ae2a8b81c0ac2aab81c0ab2ad381c0a92af381c0a82b1381c0a62b3381c0a52b4b81c0a42b6b81c0a32b8381c0a22b9b81c0a12bb381c0a12bcb81c0a02bdb81c0a02bf381c0a02c0381c0a12c1b81c0a12c2b81c0a22c3b81c0a42c4b81c0a52c5b81c0a72c6b81c0a92c7381c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 12988 :=
  Segment.checked (readColumns 128 0x224e0700c0a1ce0700bca16e0700b8a0ce07021d0e2d381381c086430b0df8e0702190c2b37b381c0b359a150a2a477381c0d56ab2994b359a150a2a66c0a45c8e0700a49d6e0700a49e0e0700a49ece0700a49f4e0700a49fee0700a4a06e0700a8a0ee0700a8a14e0700aca1ce0700b0a22e0700b4a28e0700b8a2ce0700c0a30e0700c4a34e0700cca38e0700d4a3ae0700d8a3ce0700e0a3ee0700eca40e0700f4a40e0700fca40e070108a40e070110a40e07011ca3ee070128a3ce070134a3ae070140a36e070150a32e07015ca2ee07016ca2ae07017ca26e07018ca22e07019ca1ee0701aca1ae0701bca18e0701d0a14e0701e4a10e0701f4a0ce070208a0ae07021ca06e070234a02e070248a00e0702609fce0702749f8e07028c9f4e0702a49f2e0702c09ece0702dc9e6e0702fc9dee0703249c8e07036480000000000000000000000000018ea9167a905aca116e27c5c09e171381c09d272381c09d273381c09e273b81c09e274b81c09f275381c0a1275b81c0a2275b81c0a4276381c0a6276381c0a9276381c0ac276381c0af276381c0b2275b81c0b6275381c0bb274b81c0c0273b81c0c6272b81c0cd271381c0d827fbd8604ec18239460ae0183381c0dd283b81c0da284381c0d8284b81c0d5284b81c0d2284b81c0cf285381c0cd285381c0ca285381c0c7285381c0c5285381c0c2285381c0c0285381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨88,96,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13481 :=
  Segment.checked (readColumns 128 0x21ee0702dca1ee0702d4a1ce0702cca1ce0702c4a1ae0702bca18e0702b4a16e0702aca16e0702a4a14e07029ca12e070298a0ee070290a0ce07028ca08e070288a06e070284a02e07027c9fee0702789fae0702789f6e0702749f2e0702749ece0702709e8e0702709e2e0702709dce0702709d8e0702709d2e0702749cce0702749c6e0702749c09e16ea7c5b2a016a28459aa2162290576a71075381c0de27c381c0d9280b81c0d7284b81c0d4288381c0d228b381c0d028db81c0ce290381c0cd292b81c0cc295381c0cb297381c0ca299381c0c929ab81c0c829cb81c0c829e381c0c829fb81c0c82a1381c0c82a2b81c0c82a4381c0c92a5381c0c92a6381c0ca2a7381c0cb2a8381c0cc2a9381c0cd2a9b81c0ce2aa381c0d02aab81c0d12ab381c0d32ab381c0d42abb81c0d62abb81c0d82ab381c0da2ab381c0dc2aab81c0de2aa3806a6e51a93a46a0ee1a73cc698f81a4bf868b051a0c30675161000000072b81c0dd278b81c0d327c381c0ce27eb81c0cb281381c0c9283381c0c7285381c0c5287381c0c3289381c0c228b381c0c028db81c0bf28fb81c0bd292381c0bb294381c0ba296b81c0b8299381c0b629bb81c0b529e381c0b32a0b81c0b12a3381c0af2a5b81c0ad2a8381c0ab2aab81c0a92acb81c0a72af381c0a52b1381c0a32b2b81c0a22b4b81c0a12b6381c0a02b7b81c09f2b9381c09f2bab81c09e2bbb81c09f2bd381c09f2be381c09f2bfb81c0a02c0b81c0a12c1b81c0a32c2b81c0a42c3b81c0a62c4b81c0a82c5b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 12867 :=
  Segment.checked (readColumns 128 0x226e0700d0a1ee0700cca18e0700c4a10e0702211030381b81c088440bcdfce07021d0e2e37c381c0b45a21d0e2d478b81c0ca652d16887438b55cee0690b09b22c172381c02c275b81c02b278381c02c27b381c02c27d381c02c27fb81c02d281b81c02d283381c02e285381c02f286381c030287b81c031288b81c03328a381c03428b381c03628bb81c03728cb81c03928d381c03b28db81c03d28db81c03f28e381c04228e381c04428e381c04728e381c04928db81c04c28d381c04f28cb81c05228bb81c05628ab81c059289b81c05d288b81c061287b81c065286b81c069285b81c06d284b81c071283b81c076283381c07b282381c07f281381c084280b81c08927fb81c08e27f381c09427e381c09927db81c09e27cb81c0a427c381c0aa27b381c0b027a381c0b6279381c0be277381c0c6274381c0d1200000000000000000000000000602bc598a716a28c5b4a016fa7c5c4e0702789c8e0702749cce0702749d0e0702749d2e0702789d6e07027c9d8e0702809dae0702889dae0702909dce0702989dce0702a09dce0702ac9dce0702b89dae0702c49d8e0702d49d6e0702e89d2e0702f89cee0703109cae0703289c4e07034c8210f4184ba4614e1186381c0dd286b81c0da286b81c0d6287381c0d3287b81c0d0287b81c0cd288381c0ca288381c0c7288381c0c4288381c0c2288381c0bf288381c0bc288381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨88,96,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13736 :=
  Segment.checked (readColumns 128 0x85b81c0bb285b81c0b8285b81c0b6285381c0b4285381c0b2284b81c0af284b81c0ad284381c0ab283b81c0aa283381c0a8282b81c0a6282381c0a5281381c0a3280b81c0a227fb81c0a127f381c0a027e381c09f27d381c09e27c381c09d27b381c09c27a381c09b279381c09b277b81c09b276b81c09b275381c09b273b81c09b272b81c09b271381c09b26fa705b69d16b2745a09e16427c57ea115ba8c5d4e0703789f0e070364a04e070358a14e070350a20e070344a2ee07033ca38e070334a42e07032ca4ce070328a56e070320a5ee07031ca66e070318a6ee070314a74e070310a7ce070310a82e070310a88e07030ca8ee070310a92e070310a98e070310a9ce070314aa0e070318aa4e07031caa8e070320aace070324aaee07032cab0e070330ab2e070338ab4e070340ab4e070348ab4e070350ab4e070358ab4e070360ab4e070368ab2e070370ab2e070378ab0e11ab3986aaea1a9bbc6a2f41a73e8696ff1a44186870d19ec58663241000072b81c0dc278b81c0d127bb81c0cc27e381c0c9280381c0c7282381c0c5284381c0c3285b81c0c2287b81c0c0289b81c0bf28bb81c0be28db81c0bc28fb81c0bb291b81c0ba294381c0b9296b81c0b7299381c0b629bb81c0b529e381c0b42a1381c0b22a3b81c0b12a6b81c0af2a9381c0ae2ab381c0ac2adb81c0aa2afb81c0a92b1b81c0a72b3381c0a62b4b81c0a52b6381c0a52b8381c0a42b9381c0a42bab81c0a32bc381c0a32bd381c0a32beb81c0a42bfb81c0a52c0b81c0a62c1b81c0a72c2b81c0a82c3b81c0aa2c4b81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 12476 :=
  Segment.checked (readColumns 128 0x222e0700d4a1ce0700d0a16e0700cca0ee0702251231381381c088440c0dfae070221102f37c381c0b45a21d0e2e478b81c0ca652d16887438b95cee0690b49b22d172381c02c275381c02c278381c02c27ab81c02c27d381c02d27f381c02d281381c02d283381c02e284b81c02f286b81c030288381c031289b81c03228ab81c03428bb81c03528cb81c03728db81c03928e381c03b28eb81c03d28f381c03f28fb81c04128fb81c04328fb81c04628fb81c04928fb81c04b28fb81c04e28eb81c05128db81c05528cb81c05828bb81c05c28ab81c05f289b81c063288b81c067287381c06c286381c070285381c074284381c079283381c07e282381c083281381c088280381c08d27f381c09227eb81c09727db81c09d27cb81c0a327bb81c0a827ab81c0af279b81c0b5278b81c0bd276b81c0c5273b81c0d120000000000000000000000000000064ab45a4a816ca985bca417028c5c6e07028c9c8e07028c9cce07028c9cee0702909d0e0702949d2e07029c9d2e0702a09d4e0702ac9d4e0702b49d4e0702c09d4e0702cc9d2e0702dc9d0e0702ec9cee0702fc9cce0703149c8e07032c9c4e070350801f6f3180398606e0182b81c0dd283381c0da283b81c0d7284381c0d3284b81c0d0285381c0cd285381c0cb285b81c0c8285b81c0c5285b81c0c2285b81c0c0285b81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨88,96,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13281 :=
  Segment.checked (readColumns 128 0x85b81c0bb285381c0b9285381c0b7284b81c0b4284381c0b2284381c0b1283b81c0af283381c0ad282b81c0ab282381c0aa281381c0a8280b81c0a727fb81c0a627f381c0a527e381c0a427d381c0a327cb81c0a227b381c0a127a381c0a1279381c0a1277b81c0a1276381c0a1275381c0a1273b81c0a1272b81c0a2271381c0a226fa8c5b6a416ba945a6a6166aa0588ab100075b81c0dd27cb81c0d9281381c0d6285381c0d4288b81c0d228bb81c0d028eb81c0cf291381c0cd293b81c0cc295b81c0cb297b81c0ca299b81c0ca29bb81c0c929db81c0c929f381c0c92a0b81c0c92a2381c0c92a3b81c0ca2a4b81c0ca2a6381c0cb2a7381c0cb2a8381c0cc2a9381c0cd2aa381c0ce2aab81c0cf2abb81c0d02ac381c0d22ac381c0d42acb81c0d52acb81c0d72acb81c0d92acb81c0db2ac381c0dd2ac3806aee21ab3986a8ea1a9bbc6a2f41a73e8696ff1a44186890d19ec5865f27100000072b81c0dc279381c0d227cb81c0cd27f381c0ca281b81c0c7283b81c0c5286381c0c3288381c0c228a381c0c028c381c0be28e381c0bd290381c0bb292b81c0ba295381c0b8297b81c0b629a381c0b529cb81c0b329f381c0b22a1b81c0b02a4381c0ae2a6b81c0ad2a9381c0ab2abb81c0a92ae381c0a72b0381c0a52b2381c0a42b4381c0a32b5b81c0a22b7381c0a12b8b81c0a02ba381c0a02bbb81c0a02bd381c0a02be381c0a02bfb81c0a02c0b81c0a12c2381c0a22c3381c0a32c4381c0a52c5381c0a62c6381c0a82c6b81c0ab2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12834 :=
  Segment.checked (readColumns 128 0x226e0700c4a1ee0700c0a18e0700b8a10e07021d0e2d381b81c086430b0dfce0702190c2b37c381c0b359a150a2a478b81c0d56ab2994b359a150a2a673b81a42926c8a45c8e0700a49d4e0700a49e0e0700a49eae0700a49f4e0700a49fce0700a8a04e0700a8a0ce0700aca12e0700b0a18e0700b4a1ce0700b8a20e0700c0a26e0700c4a28e0700cca2ce0700d4a2ee0700d8a30e0700e0a32e0700e8a32e0700f4a34e0700fca34e070108a34e070110a32e07011ca32e070128a30e070134a2ee070140a2ae07014ca26e07015ca22e07016ca20e070178a1ce070188a18e07019ca16e0701aca12e0701bca0ee0701d0a0ce0701e4a08e0701f4a06e070208a02e07021ca00e0702349fee0702489fae07025c9f8e0702749f6e07028c9f2e0702a49f0e0702bc9ece0702d49e6e0702f49dee0703149d2e0703448000000000000000000000000017aaf1652985a4a216c27c5bc9e1702745c6e0702709cae0702709cee0702709d2e0702749d4e0702789d6e07027c9d8e0702849dae07028c9dae0702949dae07029c9dae0702a89dae0702b49d8e0702c49d6e0702d09d4e0702e49d2e0702f89cee07030c9c8e0703289c4e07034c80206ee182b9060ee0184381c0dc284b81c0d9285381c0d6285381c0d3285b81c0d0285b81c0cd285b81c0ca285b81c0c7285b81c0c5285b81c0c2285b81c0c0285b81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)

def b16 : Box := ⟨88,92,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 128 14126 :=
  Segment.checked (readColumns 128 0x84b81c0bc284381c0ba284381c0b8283b81c0b6283381c0b4283381c0b2282b81c0b0282381c0ae281b81c0ac281381c0ab280b81c0a9280381c0a827f381c0a627eb81c0a527e381c0a427d381c0a327c381c0a227bb81c0a127ab81c0a0279b81c09f278b81c09f277b81c09e276381c09e275381c09e274381c09e272b81c09e271b81c09e2702785ba9e16d27c5ac9f168a80596a1161a88576a4179381c0d927eb81c0d6283381c0d3287381c0d028a381c0ce28d381c0cc290381c0ca292b81c0c8295381c0c7297381c0c6299381c0c429b381c0c429d381c0c329f381c0c32a0b81c0c22a2381c0c22a3b81c0c22a5381c0c32a6381c0c32a7b81c0c42a8b81c0c52a9b81c0c62aab81c0c72abb81c0c82ac381c0c92ad381c0ca2adb81c0cc2ae381c0ce2ae381c0d02aeb81c0d22aeb81c0d42aeb81c0d62aeb81c0d82ae381c0da2ae381c0dc2adb806b4e31acb9c6aeeb1ab3c06a6f51a8be869d001a5c1868d0d1a045866f221000076381c0d427ab81c0cd27db81c0c8280381c0c5282381c0c2284b81c0c0286381c0bf288381c0bd28a381c0bc28c381c0bb28e381c0b9290381c0b8292b81c0b7294b81c0b6297381c0b5299b81c0b329c381c0b229f381c0b12a1b81c0b02a4381c0ae2a7381c0ad2a9381c0ab2abb81c0aa2ae381c0a82b0381c0a72b2381c0a52b3b81c0a42b5b81c0a32b7381c0a22b8b81c0a22ba381c0a12bbb81c0a12bd381c0a02be381c0a02bfb81c0a12c0b81c0a12c2381c0a22c3381c0a32c4381c0a42c5381c0a62c5b81c0a82c6b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c128 : Segment b16 128 256 12968 :=
  Segment.checked (readColumns 128 0x89b81c031288381c030286381c02f284381c087438b8e08e0702190c2c37fb81c086430b0df2e0702cd6686430ad1e4e07032994b359a150a2a573b81c0de6a8a8dc029174381c029277381c029279b81c02927c381c02927eb81c029280b81c02a282b81c02a284381c02b286381c02c287b81c02d289b81c02e28ab81c02f28bb81c03128cb81c03228db81c03428eb81c03628f381c03828fb81c03a290381c03c290381c03e290381c041290381c043290381c046290381c04928fb81c04c28f381c04f28e381c05228d381c05628c381c05928b381c05d28a381c061289381c065288381c069287381c06d286381c072285b81c076284b81c07b283b81c080282b81c085282381c08a281381c090280381c09527fb81c09b27eb81c0a127db81c0a727cb81c0ad27bb81c0b427a381c0bb278b81c0c4275381c0d120000000000000000000000000000642a85a0a516ba885b8a117027c5c6e07027c9c8e07027c9cce07027c9cee0702809d2e0702849d4e0702889d4e0702909d6e0702989d8e0702a09d8e0702ac9d8e0702b89d8e0702c49d6e0702d49d4e0702e49d2e0702f89cee0703109cce0703289c6e07034c8200f018139c608e1182b81c0de283381c0db283b81c0d9284381c0d6284381c0d3284b81c0d0284b81c0cd284b81c0cb284b81c0c8284b81c0c6284b81c0c3284b81c0c1284b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish (Segment.join b16c0 b16c128 (by decide) (by decide)) (by decide)

def b17 : Box := ⟨92,96,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 128 14144 :=
  Segment.checked (readColumns 128 0x210e0702f4a10e0702eca0ee0702e4a0ee0702d8a0ce0702d0a0ae0702c8a0ae0702c4a08e0702bca06e0702b4a04e0702aca02e0702a8a00e0702a09fce07029c9fae0702949f8e0702909f4e07028c9f2e0702889eee0702849eae0702809e6e07027c9e2e0702789dee0702789dae0702749d6e0702749d0e0702749cce0702749c6e0702749c09d16f2745b69e16ba785a69f166a8058ca115f2885d6e07037162a837cb81c0d7281b81c0d4285b81c0d1289381c0cf28c381c0cc28f381c0ca291b81c0c9294381c0c7296b81c0c6298b81c0c529ab81c0c429cb81c0c329eb81c0c22a0381c0c22a1b81c0c22a3381c0c22a4b81c0c22a6381c0c22a7b81c0c32a8b81c0c42a9b81c0c42aab81c0c52abb81c0c72acb81c0c82ad381c0c92adb81c0cb2ae381c0cc2aeb81c0ce2af381c0d02af381c0d22af381c0d42af381c0d62af381c0d82aeb81c0db2aeb81c0dd2ae3806b6e31ad3a06b0ec1ab3c46a8f61a93ec69f011a5c2068f0f1a0c5c66f24100072b81c0db279381c0cf27cb81c0ca27f381c0c6281381c0c3283381c0c1285381c0bf287381c0be289381c0bc28b381c0bb28d381c0ba28eb81c0b9291381c0b7293381c0b6295b81c0b5298381c0b429ab81c0b329d381c0b12a0381c0b02a2b81c0af2a5381c0ad2a8381c0ac2aa381c0ab2acb81c0a92aeb81c0a82b1381c0a62b2b81c0a52b4b81c0a42b6381c0a32b7b81c0a22b9381c0a12bab81c0a12bc381c0a12bdb81c0a02beb81c0a12c0381c0a12c1381c0a22c2381c0a32c3381c0a42c4381c0a52c5381c0a72c6381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c128 : Segment b17 128 256 12939 :=
  Segment.checked (readColumns 128 0x228e0700c8a22e0700c4a1ce0700c0a14e07021d0e2e383381c087438b4e02e0702190c2c37db81c0b359a190c2b47ab81c0b359a190c2b476381c0da6a8a8db42a172b81c029275b81c029278b81c02927b381c02927d381c02927fb81c02a281b81c02a283b81c02b285381c02c287381c02d288b81c02e28a381c02f28b381c03028c381c03228d381c03328e381c03528eb81c03728f381c03928fb81c03b290381c03d290381c040290381c042290381c045290381c04728fb81c04a28f381c04d28eb81c05128db81c05428cb81c05728bb81c05b28ab81c05f289b81c063288b81c067287b81c06b286b81c070285b81c074285381c079284381c07e283381c083282381c088281b81c08d280b81c09327fb81c09827eb81c09e27e381c0a427d381c0aa27c381c0b127ab81c0b8279381c0c0276b81c0cb20000000000000000000000000000064aac5a2a616c2905baa21702845c6e0702849cae0702849cce0702849cee0702889d2e07028c9d4e0702909d4e0702989d6e0702a09d6e0702ac9d6e0702b89d6e0702c49d6e0702d09d4e0702e09d2e0702f49d0e0703089cce0703209c8e07033c9c0dc17f3d0602e918138c608e0182b81c0dc283381c0d9283381c0d7283b81c0d4284381c0d1284381c0ce284381c0cc284381c0c9284b81c0c6284b81c0c4284b81c0c2284381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish (Segment.join b17c0 b17c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨80,96,224,256,77824,98304⟩ := (cutF 88064 (cutA 88 (cutB 240 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutB 240 (cutF 82944 b4_ok b5_ok) (cutF 82944 b6_ok b7_ok))) (cutA 88 (cutF 93184 (cutB 240 b8_ok b9_ok) (cutB 240 b10_ok (cutA 84 b11_ok b12_ok))) (cutF 93184 (cutB 240 b13_ok b14_ok) (cutB 240 b15_ok (cutA 92 b16_ok b17_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
