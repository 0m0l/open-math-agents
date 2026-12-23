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
def b0 : Box := ⟨16,24,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13339 :=
  Segment.checked (readColumns 128 0x234e07029ca30e070298a2ee070294a2ae070290a26e07028ca20e070288a1ce070284a18e070284a12e070280a0ee070280a08e070280a04e07027c9fee07027c9f8e07027c9f4e0702809eee0702809e8e0702809e2e0702849dce0702849d6e0702889d0e07028c9c8e0702909c0a516ea985aea7167aa458aab15e2c05d8e0703789eee07036c9fce070360a0ae070358a14e070354a20e07034ca28e070348a30e070344a38e070340a40e070340a46e07033ca4ce07033ca52e07033ca58e070340a5ce070340a62e070344a66e070348a68e070348a6ce07034ca6ee070354a70e070358a72e07035ca74e070360a76e070368a76e07036ca76e070374a74e019cb88670e719b3b0666f21983e46550119043c40000014c9f15526455896156a4c55c90156a3855a8c1562285548915421c54c86174b81c0db4f21cdeae070355248e37e381c0d2281381c0cf284381c0cd287381c0cb289b81c0c928c381c0c728eb81c0c5291381c0c3293b81c0c1296381c0bf298381c0bc29ab81c0ba29d381c0b829fb81c0b52a1b81c0b22a4381c0af2a6381c0ac2a8381c0a92aa381c0a62ac381c0a32ae381c0a02b0381c09d2b1b81c09a2b3b81c0992b5381c0982b6b81c0982b8381c0982b9381c0982bab81c0992bc381c0992bd381c09a2be381c09b2bf381c09d2c0381c09e2c1381c0a02c2381c0a22c3381c0a52c3b81c0a72c4b81c0aa2c5381c0ad2c5b81c0b02c6381c0b42c6b81c0b72c7381c0bc2c7b81c0c02c8381c0c52c8381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13541 :=
  Segment.checked (readColumns 128 0x1dce0700c09c6e06e0c09c030175b81c030279381c03027bb81c03127e381c031280b81c032282b81c033284381c034285b81c035287381c037288b81c038289b81c03928ab81c03b28bb81c03d28c381c03f28d381c04128db81c04328e381c04528e381c04728e381c04928e381c04c28e381c04f28db81c05128db81c05428cb81c05728c381c05a28b381c05e28a381c061289381c065287b81c069286b81c06d285b81c071284b81c076283b81c07a282b81c07f282381c084281381c088280381c08d27fb81c09227f381c09727e381c09c27db81c0a127d381c0a527cb81c0aa27c381c0af27b381c0b427ab81c0b9279b81c0bf278b81c0c5276b81c0cc273381c0d6200000000000000055aa457c99163a4c59c8f16aa305b48a16fa205c4e0702189cae0702149cee0702109d2e0702109d6e0702109dae0702149dee0702149e2e0702189e6e07021c9e8e0702209ece0702289eee07022c9f0e0702349f2e07023c9f2e0702449f4e0702509f4e07025c9f4e0702689f2e0702749f2e0702809eee0702909ece0702a09e8e0702b09e2e0702c09dee0702d89d8e0702ec9d0e0703089cae070328a370271381c0d438fbe0640f0190398642e0190b81c0dc291381c0d8291381c0d5291b81c0d1291b81c0ce291b81c0cb291b81c0c8291b81c0c5291b81c0c2291b81c0bf291381c0bd291381c0ba290b81c0b8290b81c0b5290381c0b328fb81c0b128f381c0af28f381c0ad28eb81c0ab28db81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨16,24,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13123 :=
  Segment.checked (readColumns 128 0x8b381c0ab28a381c0aa289b81c0a8288b81c0a7287b81c0a7286b81c0a6285381c0a5284381c0a5283381c0a4281b81c0a4280b81c0a427f381c0a427db81c0a427cb81c0a427b381c0a4279b81c0a4278381c0a5276b81c0a5275381c0a6273b81c0a7272381c0a82702a45bcaa16cab05a4ae1642c4401d8e0703789eee07036c9fee070360a0ce070358a16e070354a22e07034ca2ae070348a34e070344a3ce070344a42e070340a4ae070340a50e070340a56e070340a5ae070344a60e070344a64e070348a68e070348a6ce07034ca70e070350a72e070354a74e070358a76e070360a78e070364a7ae070368a7ae070370a7ae070378a78e019db8c674e819c3b466cf31993e465b01192c38400000014c9a15425855293154a445528f15423454e8b152a28546881502205d4e07036d2e8b37ab81c0d427eb81c0d0281b81c0ce284b81c0cb287b81c0c928a381c0c728cb81c0c628f381c0c4292381c0c2294381c0c0296b81c0be299381c0bc29bb81c0ba29e381c0b72a0381c0b52a2b81c0b32a5381c0b02a7381c0ad2a9381c0ab2abb81c0a82adb81c0a52afb81c0a32b1381c0a02b3381c09e2b4b81c09c2b6b81c09b2b7b81c09b2b9381c09a2bab81c09a2bc381c09b2bd381c09b2beb81c09c2bfb81c09d2c0b81c09e2c1b81c0a02c2b81c0a12c3b81c0a32c4b81c0a52c5381c0a82c6381c0aa2c6b81c0ad2c7381c0b02c7b81c0b42c8381c0b82c8b81c0bc2c9381c0c02c9b81c0c52c9b81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13454 :=
  Segment.checked (readColumns 128 0x1dce0700b49c6e06d8b49c02d175b81c02d279381c02d27bb81c02e27e381c02e280381c02f282381c030284381c031285b81c032287381c033288381c035289381c03628a381c03828b381c03a28bb81c03c28c381c03e28cb81c04028d381c04228d381c04428d381c04728d381c04928d381c04c28cb81c04f28c381c05128bb81c05428b381c05828a381c05b289381c05f288381c063287381c067286b81c06b285b81c06f284b81c073283b81c078283381c07d282381c082281b81c086281381c08b280381c09027fb81c09527f381c09a27eb81c09f27e381c0a427db81c0a927d381c0ae27c381c0b327bb81c0b827ab81c0be279381c0c4277381c0cb273381c0d6200000000000000005e26058a921662385a48a16c2205ba861702145c8e0702109cce07020c9d0e07020c9d4e07020c9d8e07020c9dce0702109e0e0702149e4e0702189e6e07021c9e8e0702209eae0702289ece0702309eee0702389f0e0702409f0e07024c9f0e0702549f0e0702609f0e07026c9eee07027c9ece07028c9e8e07029c9e4e0702ac9e0e0702c09dce0702d49d6e0702ec9d0e0703049cae070324a290871381c0d438d3ec636f318e3a4638e218eb81c0de28eb81c0da28f381c0d728f381c0d428f381c0d128fb81c0ce28fb81c0cb28fb81c0c828fb81c0c528f381c0c228f381c0c028f381c0bd28eb81c0bb28eb81c0b928e381c0b628db81c0b428d381c0b228d381c0b028cb81c0ae28bb81c0ac2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨16,24,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13386 :=
  Segment.checked (readColumns 128 0x8d381c0a728cb81c0a628bb81c0a428b381c0a328a381c0a2289381c0a1287b81c0a0286b81c09f285b81c09f284b81c09e283381c09e282381c09d280b81c09d27f381c09d27e381c09d27cb81c09d27b381c09d279b81c09d278381c09d276b81c09e275381c09e273b81c09f271b81c0a02702805b6a1169a88594a31612945d8e0703789eee07036c9fee070360a0ce070354a16e07034ca22e070344a2ae07033ca34e070338a3ce070334a44e070330a4ae07032ca50e07032ca56e07032ca5ce07032ca62e07032ca66e070330a6ae070330a6ee070334a72e070338a76e07033ca78e070340a7ae070348a7ce07034ca7ee070354a80e070358a80e070360a80e070368a7ee070370a7ce070378a7ae119e394674eb19bbc0668f71983f865308100000000000000074b81c0db27a381c0d427db81c0d1280b81c0ce283381c0cc286381c0ca288b81c0c928ab81c0c728d381c0c528fb81c0c4292381c0c2294b81c0c0297381c0be299381c0bd29bb81c0bb29e381c0b82a0381c0b62a2b81c0b42a5381c0b12a7381c0af2a9381c0ac2ab381c0a92ad381c0a72af381c0a42b1381c0a12b2b81c09f2b4381c09e2b5b81c09d2b7381c09d2b8b81c09d2ba381c09d2bb381c09d2bcb81c09e2bdb81c09f2beb81c0a02bfb81c0a12c0b81c0a22c1b81c0a42c2b81c0a62c3381c0a92c4381c0ab2c4b81c0ae2c5b81c0b12c6381c0b42c6b81c0b82c7381c0bc2c7b81c0c12c7b81c0c62c8381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13209 :=
  Segment.checked (readColumns 128 0x77381c030271b81b82f2700bc5d6e0700c09e4e0700c09f0e0700c09fae0700c4a02e0700c8a0ae0700c8a12e0700cca18e0700d0a1ee0700d8a24e0700dca2ae0700e0a2ee0700e8a32e0700f0a36e0700f4a3ae0700fca3ce070104a3ee07010ca40e070118a40e070120a42e070128a42e070134a42e070140a40e07014ca3ee070154a3ce070164a38e070170a34e07017ca2ee07018ca2ae07019ca24e0701aca20e0701bca1ae0701cca16e0701e0a12e0701f0a0ee070204a08e070218a06e070228a02e07023c9fee0702509fae0702649f8e0702789f4e07028c9f2e0702a09eee0702b49ece0702c89e8e0702e09e4e0702f49dee0703109d8e07032c9cae070358800000000000000000174a0162a6059a93169a405b28e16f2305c4e07022c9c8e0702289cce0702249d0e0702249d4e0702289d6e0702289dae07022c9dce0702309e0e0702349e2e0702389e4e0702409e6e0702489e8e0702509e8e0702589eae0702649eae07026c9eae0702789e8e0702889e6e0702949e4e0702a49e2e0702b49dee0702c89dae0702dc9d4e0702f09d0e0703089cae070328a250871381c0d438cbe8634f218dba0638e118eb81c0dd28f381c0da28f381c0d628fb81c0d328fb81c0d0290381c0cd290381c0ca290381c0c7290381c0c4290381c0c1290381c0be290381c0bc28fb81c0b928fb81c0b728fb81c0b428f381c0b228eb81c0b028eb81c0ad28e381c0ab28db81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨16,24,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13270 :=
  Segment.checked (readColumns 128 0x8b381c0ab28ab81c0a9289b81c0a8289381c0a7288381c0a6287381c0a5286381c0a4284b81c0a3283b81c0a3282b81c0a2281381c0a2280381c0a127eb81c0a127db81c0a127c381c0a127ab81c0a1279b81c0a1278381c0a1276b81c0a2275381c0a2273b81c0a3272381c0a42702945b8a616b29c59ca8162aa8576ae176381c0de27c381c0da280381c0d8283381c0d6286381c0d4289381c0d228bb81c0d028db81c0cf28fb81c0ce291b81c0cd293381c0cc295381c0cc296b81c0cc298381c0cc299381c0cc29ab81c0cd29bb81c0cd29cb81c0ce29db81c0cf29eb81c0d029f381c0d129fb81c0d32a0381c0d42a0b81c0d52a1381c0d72a1381c0d92a1381c0db2a0b81c0dd2a0b8067ee219f39c678ec19d3c866cf81993fc65909100000000000000075381c0da27ab81c0d327e381c0cf281381c0cd284381c0cb286b81c0c9289381c0c728bb81c0c528e381c0c4290b81c0c2293381c0c1295381c0bf297b81c0bd29a381c0bc29cb81c0ba29f381c0b82a1381c0b62a3b81c0b42a6381c0b22a8381c0b02aa381c0ad2acb81c0ab2aeb81c0a92b0381c0a62b2381c0a42b4381c0a22b5b81c0a12b7381c0a02b8b81c09f2ba381c09f2bb381c09f2bcb81c09f2bdb81c09f2bf381c0a02c0381c0a12c1381c0a22c2381c0a42c3381c0a52c4381c0a72c4b81c0a92c5b81c0ac2c6381c0ae2c7381c0b12c7b81c0b52c8381c0b82c8b81c0bc2c9381c0c12c9381c0c62c9b81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13129 :=
  Segment.checked (readColumns 128 0x1dce0700b49c6e06d8b09c02c175b81c02c279381c02d27c381c02d27eb81c02e280b81c02f282b81c02f284b81c030286381c031287b81c033289381c03428a381c03528b381c03728c381c03928d381c03a28db81c03c28e381c03e28eb81c04128f381c04328f381c04528fb81c04828f381c04a28f381c04d28f381c05028eb81c05328e381c05628d381c05928c381c05d28ab81c061289b81c065288b81c069287b81c06d286b81c071285b81c076284b81c07a283b81c07f282b81c084281b81c088281381c08d280381c09227fb81c09727eb81c09c27e381c0a127d381c0a627cb81c0ab27bb81c0b127ab81c0b6279b81c0bc278b81c0c3276b81c0ca273381c0d620000000000000000005ca7858696165a485a48e16c2305ba8a1702245c6e0702209cae0702209cee0702209d2e0702209d6e0702249d8e0702249dce0702289dee07022c9e0e0702349e2e0702389e4e0702409e6e0702489e6e0702549e6e07025c9e6e0702689e6e0702749e6e0702809e4e0702909e2e0702a09e0e0702b09dce0702c49d8e0702d89d4e0702ec9d0e0703089cae0703289c4e070350a24ff18abd862cec18bb90630e018cb81c0dc28d381c0d928d381c0d628db81c0d328db81c0d028db81c0cd28e381c0ca28e381c0c728e381c0c428e381c0c228db81c0bf28db81c0bc28db81c0ba28d381c0b828d381c0b528cb81c0b328cb81c0b128c381c0af28bb81c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨24,32,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13368 :=
  Segment.checked (readColumns 128 0x8db81c0a828cb81c0a628c381c0a528b381c0a328a381c0a2289381c0a2288381c0a1286b81c0a0285b81c09f284b81c09f283381c09f282381c09e280b81c09e27f381c09e27e381c09e27cb81c09e27b381c09e279b81c09f278381c09f276b81c0a0275381c0a0273b81c0a1272381c0a227028c5b8a416b29859aa71622a4572af177b81c0dd27cb81c0da280381c0d8283b81c0d6286381c0d4288b81c0d228b381c0d128d381c0d028f381c0cf291381c0cf292b81c0ce294381c0ce295b81c0ce297381c0ce298381c0cf299381c0d029ab81c0d029b381c0d129c381c0d229d381c0d329db81c0d429e381c0d629eb81c0d729eb81c0d929f381c0da29f381c0dc29eb81c0de29e380676e319d3a0670ed19abcc662fa19640c6431110000000532685509615524c55490154a385528c153a2854c891512205d8e070365328b37b381c0d427eb81c0d1281b81c0cf284381c0cc287381c0ca289b81c0c928c381c0c728eb81c0c5291381c0c3293b81c0c1295b81c0be298381c0bc29ab81c0ba29d381c0b729f381c0b52a1b81c0b22a3b81c0af2a6381c0ac2a8381c0a92aa381c0a62ac381c0a32ae381c0a02b0381c09d2b1b81c09b2b3b81c0992b5381c0982b6b81c0982b8381c0982b9381c0982bab81c0992bbb81c09a2bd381c09b2be381c09c2bf381c09d2c0381c09f2c1381c0a12c2381c0a32c3381c0a52c3b81c0a72c4b81c0aa2c5381c0ad2c5b81c0b02c6381c0b42c6b81c0b82c7381c0bc2c7b81c0c12c8381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13461 :=
  Segment.checked (readColumns 128 0x1e8e0700c09d8e070221103036d8c05c4e0700c09d8e0700c09e6e0700c09f0e0700c49fae0700c4a02e0700c8a0ae0700cca10e0700d0a18e0700d4a1ce0700d8a22e0700e0a26e0700e4a2ce0700eca2ee0700f4a32e0700f8a34e070100a36e070108a38e070114a3ae07011ca3ae070124a3ae070130a3ae070138a38e070144a36e070150a34e07015ca32e070168a2ee070178a28e070184a24e070194a20e0701a4a1ae0701b4a16e0701c4a12e0701d8a0ee0701e8a0ae0701fca08e07020ca04e070220a00e0702349fee0702489fae07025c9f8e0702709f6e0702809f4e0702949f2e0702a89eee0702bc9ece0702d09e8e0702e89e4e0702fc9e0e0703189d8e0703349c6e07036c8000000000000000160a7160268592951682445ac8e16e22c5c08a171b81c088272b81c088274381c087275381c087276381c087277381c088278381c089278b81c089279b81c08b27a381c08c27ab81c08d27bb81c08f27c381c09127c381c09327cb81c09627cb81c09827cb81c09b27c381c09e27c381c0a227b381c0a527ab81c0a9279b81c0ad278381c0b2277381c0b7275b81c0bd274381c0c4289c31c8e070330e37007035ca3cf618f3b863ee4190381c0de290381c0db290b81c0d7290b81c0d4290b81c0d0291381c0cd291381c0ca291381c0c7291381c0c4291381c0c1291381c0be290b81c0bc290b81c0b9290381c0b7290381c0b428fb81c0b228f381c0b028f381c0ae28eb81c0ac28e381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨24,32,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13147 :=
  Segment.checked (readColumns 128 0x22ee0702aca2ae0702a8a28e0702a0a24e07029ca20e070298a1ce070294a18e070294a14e070290a0ee07028ca0ae07028ca04e07028ca00e07028c9fae0702889f6e0702889f0e0702889eae07028c9e4e07028c9e0e07028c9dae0702909d4e0702949cee0702949c8e0702989c0a716eaa45aeaa1682b058caf15cad841dee0703749f2e070368a02e070360a0ee070358a1ae070350a24e07034ca2ee070348a36e070344a3ee070340a46e07033ca4ce07033ca54e07033ca5ae07033ca5ee07033ca64e070340a68e070344a6ce070344a70e070348a74e07034ca78e070350a7ae070354a7ce070358a7ee070360a7ee070364a80e07036ca80e070370a7ee070378a7ee019f390678e919d3b866ef419a3ec65f03193440400000013e9d151a5c54a94152a445488f151a345448c1502285388a176b81c0d927bb81c0d327f381c0d0282381c0cd285381c0cb287b81c0c928a381c0c728cb81c0c528f381c0c3291b81c0c1294381c0bf296b81c0bd299381c0bb29bb81c0b929db81c0b72a0381c0b52a2b81c0b22a4b81c0b02a7381c0ad2a9381c0ab2ab381c0a82ad381c0a62af381c0a32b1381c0a02b3381c09e2b4b81c09c2b6381c09b2b7b81c09b2b9381c09b2bab81c09b2bc381c09b2bd381c09b2be381c09c2bfb81c09d2c0b81c09e2c1b81c0a02c2b81c0a12c3b81c0a32c4b81c0a62c5381c0a82c6381c0ab2c6b81c0ad2c7381c0b12c7b81c0b42c8381c0b82c8b81c0bc2c9381c0c12c9b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13384 :=
  Segment.checked (readColumns 128 0x7a381c02d276381c087438b4db42d171381c02d276381c02d279381c02d27c381c02e27e381c02e280b81c02f282b81c030284381c031285b81c032287381c033288381c035289b81c03628ab81c03828b381c03a28c381c03c28cb81c03d28d381c04028d381c04228db81c04428db81c04728db81c04928d381c04c28d381c04e28cb81c05128c381c05428bb81c05828ab81c05b289b81c05f288b81c063287b81c067286b81c06b285b81c06f284b81c073283b81c078283381c07c282381c081281b81c086280b81c08b280381c09027fb81c09527f381c09a27eb81c09f27db81c0a427d381c0a927cb81c0ae27c381c0b327b381c0b827a381c0be278b81c0c5276b81c0cc271b81c0da2000000000000000005f26458e9316723c5a88c16d2285be88171381c087272381c086273b81c086274b81c086275b81c086276b81c086277b81c087278381c088279381c089279b81c08a27a381c08c27ab81c08e27b381c09027bb81c09227bb81c09427bb81c09727bb81c09a27bb81c09d27b381c0a127ab81c0a4279b81c0a8279381c0ad277b81c0b1276b81c0b6275381c0bc274381c0c3272b81c0cb28a411c0d728cbe4634f118d39c636e018e381c0dd28e381c0d928eb81c0d628eb81c0d328eb81c0d028f381c0cd28f381c0ca28f381c0c728f381c0c428eb81c0c128eb81c0bf28eb81c0bc28e381c0ba28e381c0b828db81c0b528d381c0b328d381c0b128cb81c0af28c381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨24,32,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13494 :=
  Segment.checked (readColumns 128 0x234e0702a0a32e07029ca30e070294a2ce07028ca2ae070288a26e070284a22e070280a1ee07027ca18e070278a14e070274a10e070274a0ae070270a06e070270a00e0702709fce0702709f6e07026c9f0e07026c9eae0702709e4e0702709dee0702709d8e0702709d2e0702749cce0702749c6e0702789be9f16ca805a2a116428857ea4177b81c0dd27cb81c0da280b81c0d7283b81c0d5286b81c0d2289381c0d028bb81c0cf28db81c0cd28fb81c0cc291b81c0cb293b81c0ca295381c0ca296b81c0c9298381c0ca299b81c0ca29ab81c0ca29bb81c0cb29cb81c0cc29db81c0cd29eb81c0ce29f381c0cf2a0381c0d02a0b81c0d22a1381c0d32a1381c0d52a1b81c0d72a1b81c0d92a1381c0db2a1381c0dd2a0b8067ee219f39c678ec19cbc866cf9198c006550a10000000000000076381c0d927ab81c0d327e381c0d0280b81c0cd283b81c0cc286381c0ca288381c0c828ab81c0c728d381c0c528fb81c0c3292381c0c2294381c0c0296b81c0be299381c0bc29bb81c0ba29db81c0b82a0381c0b62a2b81c0b42a4b81c0b12a7381c0af2a9381c0ac2ab381c0aa2ad381c0a72af381c0a42b1381c0a22b2b81c0a02b4381c09f2b5b81c09e2b7381c09d2b8b81c09d2b9b81c09d2bb381c09d2bc381c09e2bdb81c09f2beb81c0a02bfb81c0a12c0b81c0a32c1b81c0a52c2b81c0a72c3381c0a92c4381c0ab2c4b81c0ae2c5b81c0b12c6381c0b52c6b81c0b82c7381c0bd2c7381c0c12c7b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13110 :=
  Segment.checked (readColumns 128 0x7a381c030276381c088440c0db630171381c030276381c030279b81c03027c381c03027eb81c031281381c032283381c032284b81c033286b81c034288381c036289b81c03728ab81c03828bb81c03a28cb81c03c28db81c03d28eb81c03f28f381c04128fb81c043290381c046290b81c048290b81c04a290b81c04d290b81c050290b81c052290381c05528fb81c05828eb81c05c28d381c05f28c381c06328ab81c067289b81c06b288381c06f287381c073285b81c078284b81c07c283b81c081282381c085281381c08a280b81c08f27fb81c09427eb81c09927db81c09e27d381c0a327c381c0a827bb81c0ad27ab81c0b2279b81c0b8278b81c0be277b81c0c5275b81c0cd271381c0db200000000000000000005ea8458e9a167a545aa9216da405c08e171381c08d272381c08c273381c08c274381c08c275381c08d276381c08d276b81c08e277381c08f278381c091278b81c092279381c094279b81c096279b81c098279b81c09b27a381c09d279b81c0a0279b81c0a3279381c0a7278b81c0ab278381c0af277381c0b3276381c0b8275381c0be273b81c0c4272381c0cc289411c0d828bbe0632f018d398636e018db81c0dc28e381c0d928eb81c0d528eb81c0d228f381c0cf28f381c0cc28fb81c0c928fb81c0c628fb81c0c328fb81c0c028fb81c0bd28fb81c0bb28f381c0b828f381c0b628eb81c0b328eb81c0b128e381c0af28e381c0ad28db81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨24,32,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13376 :=
  Segment.checked (readColumns 128 0x8b381c0ac28ab81c0aa28a381c0a8289381c0a7288b81c0a6287b81c0a4286b81c0a4285b81c0a3284b81c0a2283381c0a1282381c0a1281381c0a127fb81c0a027eb81c0a027d381c0a027bb81c0a027ab81c0a0279381c0a0277b81c0a0276381c0a1274b81c0a1273381c0a2271b81c0a227028c5b6a416aa94598a7161aa0570ad177b81c0dd27d381c0da281381c0d7284381c0d5287381c0d3289b81c0d128c381c0cf28eb81c0ce290b81c0cd292b81c0cc294381c0cb296381c0cb297b81c0cb299381c0cb29a381c0cb29bb81c0cc29cb81c0cc29db81c0cd29eb81c0ce29fb81c0cf2a0381c0d02a1381c0d12a1b81c0d32a1b81c0d42a2381c0d62a2b81c0d72a2b81c0d92a2381c0db2a2381c0dd2a1b80684e41a03a067cee19dbcc670fa19a40465b0b10000000000000076381c0d827b381c0d227eb81c0ce281381c0cc284381c0ca286b81c0c8289381c0c728bb81c0c528db81c0c3290381c0c2292b81c0c0295381c0bf297b81c0bd29a381c0bb29c381c0ba29eb81c0b82a1381c0b62a3b81c0b42a5b81c0b22a8381c0b02aa381c0ad2ac381c0ab2ae381c0a92b0381c0a62b2381c0a42b4381c0a22b5b81c0a12b7381c0a02b8b81c0a02b9b81c09f2bb381c09f2bcb81c09f2bdb81c0a02beb81c0a02c0381c0a12c1381c0a22c2381c0a42c3381c0a52c4381c0a72c4b81c0aa2c5b81c0ac2c6381c0af2c6b81c0b22c7b81c0b52c8381c0b92c8b81c0bd2c8b81c0c12c9381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13022 :=
  Segment.checked (readColumns 128 0x1e8e0700b49d8e07021d0e2d36d0b45c4e0700b49d8e0700b49e6e0700b49f0e0700b49fae0700b8a02e0700bca0ae0700bca12e0700c0a18e0700c4a1ee0700cca24e0700d0a28e0700d4a2ee0700dca30e0700e4a34e0700e8a38e0700f0a3ae0700f8a3ce070104a3ce07010ca3ee070114a3ee070120a3ee070128a3ee070134a3ce070140a3ae07014ca38e070158a34e070164a30e070174a2ce070184a26e070194a22e0701a4a1ee0701b4a1ae0701c4a16e0701d4a12e0701e8a0ee0701fca0ae07020ca06e070220a02e070234a00e0702489fce07025c9fae0702709f6e0702849f4e0702989f0e0702ac9eee0702c49eae0702dc9e6e0702f49e0e0703109d8e0703309c6e07036880000000000000000001769f162a6059a94169a405b28e16f2305c08b172381c08b273381c08b273b81c08b274b81c08b275b81c08c276381c08d277381c08e277b81c08f278381c091278b81c092278b81c094279381c097279381c099279381c09c279381c09f279381c0a2278b81c0a6278381c0aa277b81c0ae276b81c0b2275b81c0b7274b81c0bd273b81c0c4272381c0cc27035c622fc189bd0628ea18b38c62ee018bb81c0db28c381c0d828cb81c0d528cb81c0d228d381c0cf28d381c0cc28d381c0c928db81c0c628db81c0c328d381c0c128d381c0be28d381c0bc28d381c0b928cb81c0b728cb81c0b428c381c0b228bb81c0b028bb81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨16,24,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12892 :=
  Segment.checked (readColumns 128 0x224e0702bca20e0702b4a1ee0702b0a1ae0702aca16e0702aca10e0702a8a0ce0702a8a08e0702a4a02e0702a49fee0702a49f8e0702a49f4e0702a49eee0702a49e8e0702a49e4e0702a49dee0702a89d8e0702a89d2e0702ac9cce0702b09c8e0702b49c0ae16eabc5b0b11692d0590b9100076b81c0dd27c381c0da280381c0d8283381c0d6286381c0d5289381c0d428b381c0d328db81c0d228fb81c0d2291b81c0d1293381c0d1294b81c0d1296381c0d1297b81c0d1299381c0d229a381c0d229b381c0d329c381c0d429d381c0d529db81c0d629e381c0d729eb81c0d829f381c0d929fb81c0db29fb81c0dc29fb81c0de29f38067ae419e3a4674ee19c3d066afa1984086510d10000000502705469715225054892151a405448e150a3453e8c14ea2c5328b175381c0da27b381c0d327f381c0cf282381c0cc285381c0ca288381c0c828ab81c0c628db81c0c4290381c0c2292b81c0c0295381c0be297b81c0bd29a381c0bb29cb81c0b929eb81c0b72a1381c0b52a3b81c0b32a6381c0b02a8381c0ae2aa381c0ac2acb81c0aa2aeb81c0a72b0b81c0a52b2b81c0a32b4381c0a02b6381c09f2b7b81c09e2b9381c09d2bab81c09d2bc381c09d2bd381c09d2beb81c09d2bfb81c09e2c1381c09e2c2381c0a02c3381c0a12c4381c0a22c5381c0a42c6381c0a62c6b81c0a82c7b81c0ab2c8381c0ae2c8b81c0b12c9381c0b42c9b81c0b82ca381c0bc2cab81c0c02cb381c0c52cb381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13383 :=
  Segment.checked (readColumns 128 0x1dce0700a89c6e06d8a89c02a175b81c02a278b81c02a27bb81c02b27e381c02b280381c02c282381c02d283b81c02e285381c02f286b81c031287b81c032288b81c033289b81c03528ab81c03728b381c03928bb81c03b28c381c03d28c381c03f28c381c04128c381c04428c381c04628c381c04928bb81c04c28b381c04f28ab81c05228a381c055289b81c059288b81c05c288381c060287381c064286381c068285b81c06d284b81c071284381c076283b81c07b282b81c07f282381c084281b81c089281381c08e280b81c093280381c09827fb81c09d27f381c0a227eb81c0a727e381c0ac27d381c0b127c381c0b727b381c0bc279b81c0c3277b81c0ca273b81c0d6200000000000000005ca5c586911652305a08916b21c5b68517020c5c6e0702089cae0702049cee0702049d4e0702049d6e0702089dae0702089dee07020c9e2e0702109e4e0702149e6e07021c9e8e0702209eae0702289ece0702309eee07023c9eee0702449eee0702509eee07025c9ece0702689eae0702789e8e0702849e6e0702989e2e0702a89dee0702bc9dae0702d09d6e0702e89d0e0703049cae0703249c4e070350a28ff18abdc62ced18bb94630e018cb81c0dd28cb81c0da28d381c0d628d381c0d328d381c0d028d381c0ce28d381c0cb28d381c0c828d381c0c628d381c0c328cb81c0c128cb81c0be28c381c0bc28c381c0ba28bb81c0b828b381c0b628ab81c0b428a381c0b2289b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨16,20,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13483 :=
  Segment.checked (readColumns 128 0x21ae0702cca18e0702c4a14e0702c0a10e0702c0a0ce0702bca08e0702b8a04e0702b8a00e0702b49fae0702b49f6e0702b49f2e0702b09ece0702b09e8e0702b09e2e0702b09dee0702b09d8e0702b49d4e0702b49cee0702b89cae0702b89c4e0702bc9beb016e2c45b0b3169ad459ab8100079381c0da27e381c0d7282381c0d5285381c0d4288381c0d228ab81c0d128d381c0d128f381c0d0291381c0d0293381c0d0294b81c0d0296381c0d0297b81c0d0299381c0d029ab81c0d129bb81c0d229cb81c0d229db81c0d329e381c0d429f381c0d529fb81c0d72a0381c0d82a0b81c0d92a0b81c0db2a0b81c0dc2a0b81c0de2a0b80680e519fba467aee19d3d066efa199c086590c10053a6c5529715525055692155a405568e155a345548b154a2855089153a2054a87151a185428514ea145e2e070351248a37db81c0ce281381c0cb284b81c0c8287b81c0c628ab81c0c428d381c0c228fb81c0c0292b81c0be295381c0bc297b81c0ba29a381c0b929cb81c0b729f381c0b52a1b81c0b32a3b81c0b12a6381c0af2a8b81c0ad2aab81c0ab2acb81c0a92aeb81c0a62b1381c0a42b2b81c0a22b4b81c0a02b6b81c09e2b8381c09d2b9b81c09c2bb381c09b2bcb81c09b2be381c09b2bfb81c09b2c0b81c09b2c1b81c09c2c3381c09c2c4381c09d2c5381c09f2c6381c0a02c7381c0a22c7b81c0a42c8b81c0a72c9381c0a92ca381c0ac2cab81c0af2cb381c0b32cbb81c0b72cc381c0bb2cc381c0c02ccb81c0c52ccb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13863 :=
  Segment.checked (readColumns 128 0x1dce07009c9c6e070379ba26373381c027277b81c02727ab81c02727d381c02827fb81c028281b81c029283b81c02a285381c02b286b81c02c288381c02d289381c02f28a381c03028b381c03228bb81c03428c381c03628cb81c03828d381c03a28d381c03c28d381c03e28d381c04128d381c04328cb81c04628cb81c04928c381c04c28bb81c04f28b381c05228ab81c056289b81c05a289381c05d288381c061287b81c066287381c06a286381c06e285b81c073285381c078284b81c07c284381c081283b81c086283381c08b282b81c091282381c096281b81c09b281381c0a0280b81c0a5280381c0aa27f381c0af27e381c0b527d381c0bb27bb81c0c1279381c0c9274b81c0d520000000000000005b2545808e16422859c8616a2105b28216f2005c07f172381c07e273b81c07e274b81c07e275b81c07e276b81c07e277b81c07f278b81c080279381c08127a381c08327ab81c08427b381c08627bb81c08827c381c08a27c381c08c27cb81c08f27cb81c09227cb81c09527c381c09827c381c09c27bb81c0a027ab81c0a427a381c0a8279381c0ad277b81c0b3276b81c0b9275381c0c0273b81c0c8288c11c8e07034ce2af718b3bc62ee718bb88630e018c381c0dc28c381c0d928cb81c0d628cb81c0d428cb81c0d128c381c0ce28c381c0cc28c381c0c928c381c0c728bb81c0c528b381c0c328b381c0c128ab81c0be28a381c0bd289b81c0bb289381c0b9288b81c0b7288381c0b5287b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨20,24,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13513 :=
  Segment.checked (readColumns 128 0x21ce0702cca18e0702c4a16e0702c0a12e0702bca0ee0702bca0ae0702b8a06e0702b4a02e0702b49fce0702b09f8e0702b09f4e0702b09eee0702b09eae0702ac9e4e0702ac9e0e0702b09dae0702b09d6e0702b09d0e0702b49cce0702b49c6e0702b89c0af16eac05b4b116aacc5a0b5163ae4401dae07036c9f2e070360a02e070358a10e070350a1ce07034ca26e070348a30e070344a3ae070340a42e07033ca4ae07033ca50e07033ca58e07033ca5ee07033ca64e070340a68e070340a6ee070344a72e070344a76e070348a7ae07034ca7ce070350a80e070354a82e07035ca84e070360a84e070364a86e07036ca86e070374a86e070378a84e11a0b94680ea19f3bc676f519c3ec66903196c344014a9b15425c55294154a4855490154a385528d154a2c5508a15322454a88151a1c5428614f2145d6e0703612e8837bb81c0d027fb81c0cc283381c0c9286381c0c6289381c0c428c381c0c228eb81c0c0291381c0bf293b81c0bd296381c0bb298b81c0b929b381c0b729db81c0b62a0381c0b42a2b81c0b22a5381c0b02a7381c0ae2a9b81c0ac2abb81c0aa2adb81c0a72afb81c0a52b1b81c0a32b3b81c0a12b5b81c09f2b7381c09e2b9381c09c2bab81c09c2bc381c09b2bd381c09b2beb81c09b2c0381c09b2c1381c09b2c2b81c09c2c3b81c09d2c4b81c09e2c5b81c0a02c6b81c0a12c7b81c0a32c8381c0a52c9381c0a82c9b81c0ab2ca381c0ae2cab81c0b12cb381c0b52cbb81c0b92cc381c0bd2ccb81c0c22ccb81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13813 :=
  Segment.checked (readColumns 128 0x78b81c027274381c08341898dc026175b81c027279381c02727c381c02727eb81c028280b81c029282b81c029284b81c02a286381c02c287b81c02d288b81c02e289b81c03028ab81c03128bb81c03328c381c03528cb81c03728d381c03928d381c03b28d381c03d28d381c04028d381c04228d381c04528cb81c04828c381c04a28c381c04d28bb81c05128ab81c05428a381c058289381c05b288b81c05f288381c063287381c068286b81c06c286381c070285b81c075284b81c07a284381c07f283b81c084283381c089282b81c08e282381c093281b81c098281381c09d280b81c0a2280381c0a727fb81c0ad27eb81c0b227db81c0b827c381c0be27a381c0c5277381c0cf200000000000000005c2545828f164a2c59e8716aa145b48316fa045c4e0702009cae0702009cee0701fc9d2e0701fc9d6e0702009dae0702009dee0702049e2e0702089e4e07020c9e8e0702109eae0702189ece0702209eee0702289f0e0702309f0e07023c9f0e0702449f0e0702509f0e0702609f0e07026c9eee07027c9ece07028c9e8e07029c9e4e0702b09e0e0702c49dce0702d89d6e0702f49d0e0703109cae070338a28fb18abc862ce918bb9062ee018c381c0dd28c381c0da28c381c0d728c381c0d428c381c0d228c381c0cf28c381c0cd28c381c0ca28bb81c0c828bb81c0c528b381c0c328b381c0c128ab81c0bf28a381c0bd289b81c0bb289381c0b9289381c0b7288381c0b6287b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨16,24,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13126 :=
  Segment.checked (readColumns 128 0x224e0702bca20e0702b4a1ee0702b0a1ce0702aca18e0702a8a14e0702a4a10e0702a0a0ae0702a0a06e07029ca02e07029c9fce0702989f8e0702989f4e0702989eee0702989e8e0702989e4e0702989dee0702989d8e0702989d2e07029c9cce0702a09c6e0702a09c0a916eaa85b0ac168ab858eb010076b81c0dd27c381c0da280381c0d8283b81c0d6286b81c0d4289b81c0d228c381c0d128e381c0d0290381c0cf292381c0ce294381c0cd295b81c0cd297381c0cd298b81c0cd29a381c0cd29b381c0ce29cb81c0ce29db81c0cf29eb81c0d029f381c0d12a0381c0d22a0b81c0d32a1381c0d52a1b81c0d62a2381c0d82a2381c0d92a2381c0db2a1b81c0dd2a1b80682e31a03a067ced19e3cc672f919ac0465d0a100000000000000075381c0da27ab81c0d227eb81c0ce281b81c0cb284b81c0c9287381c0c7289b81c0c528c381c0c428eb81c0c2291381c0c0293b81c0bf296381c0bd298b81c0bc29b381c0ba29db81c0b92a0381c0b72a2381c0b52a4b81c0b42a7381c0b22a9381c0b02abb81c0ae2adb81c0ac2afb81c0aa2b1b81c0a82b3b81c0a62b5381c0a42b6b81c0a32b8b81c0a22b9b81c0a22bb381c0a12bcb81c0a12be381c0a12bf381c0a12c0381c0a22c1b81c0a22c2b81c0a32c3b81c0a52c4b81c0a62c5b81c0a82c6381c0aa2c7381c0ac2c7b81c0af2c8b81c0b22c9381c0b52c9b81c0b82ca381c0bc2cab81c0c12cab81c0c62cb381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13016 :=
  Segment.checked (readColumns 128 0x1dce0700a89c6e06d8a49c029175b81c029279381c02a27bb81c02a27e381c02b280b81c02c282b81c02c284381c02d285b81c02e287381c030288b81c031289b81c03228ab81c03428bb81c03628cb81c03828d381c03a28db81c03c28e381c03e28e381c04028e381c04228e381c04528e381c04828e381c04a28db81c04d28d381c05028cb81c05328c381c05728b381c05b28a381c05e289381c062288381c066287381c06b286381c06f285b81c073284b81c078283b81c07d283381c082282381c087281b81c08c280b81c091280381c09627fb81c09b27eb81c0a027e381c0a527db81c0aa27cb81c0af27bb81c0b527ab81c0bb279381c0c2277381c0ca273381c0d620000000000000000005ba70584951652405a08d16b2285b68917021c5c4e0702189c8e0702189cce0702189d0e0702189d4e07021c9d6e0702209dae0702249dce0702289dee07022c9e0e0702349e2e07023c9e4e0702449e4e07024c9e4e0702589e4e0702649e4e0702709e4e07027c9e2e07028c9e0e07029c9dee0702ac9dae0702c09d8e0702d49d4e0702ec9d0e0703049cae0703249c4e070350821afc187bc8622e9189b8c628e018ab81c0dc28ab81c0d928b381c0d628b381c0d328bb81c0d028bb81c0cd28bb81c0ca28bb81c0c828bb81c0c528bb81c0c328bb81c0c028b381c0be28b381c0bb28ab81c0b928ab81c0b728a381c0b5289b81c0b3289b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨16,20,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13512 :=
  Segment.checked (readColumns 128 0x21ae0702cca18e0702c4a16e0702c0a12e0702bca0ee0702b8a0ce0702b4a08e0702b0a04e0702ac9fee0702ac9fae0702a89f6e0702a89f2e0702a49ece0702a49e8e0702a49e4e0702a49dee0702a49dae0702a49d4e0702a49d0e0702a49cae0702a89c4e0702a89c0ab16e2b05b0ad169ab8598b0161acc41e6e0703689f8e07035ca08e070354a16e07034ca22e070344a2ce070340a36e070338a3ee070334a46e070334a4ee070330a56e070330a5ce070330a62e070330a68e070330a6ee070330a72e070334a76e070338a7ce070338a7ee07033ca82e070340a84e070348a88e07034ca8ae070350a8ae070358a8ce070360a8ce070364a8ce070370a8ae070378a8ae01a2394684e91a03b867cf419dbe866f01198c2864b1910000000000000078b81c0d327d381c0cd280b81c0c9284381c0c7286b81c0c5289b81c0c328c381c0c128eb81c0bf291381c0be293b81c0bc296381c0bb298b81c0b929b381c0b829db81c0b62a0381c0b52a2b81c0b32a5381c0b22a7381c0b02a9b81c0ae2abb81c0ac2ae381c0ab2b0381c0a92b2381c0a72b4381c0a52b5b81c0a32b7b81c0a22b9381c0a12bab81c0a02bc381c09f2bdb81c09f2beb81c09f2c0381c09f2c1381c09f2c2b81c09f2c3b81c0a02c4b81c0a12c5b81c0a32c6b81c0a42c7b81c0a62c8381c0a82c9381c0aa2c9b81c0ad2ca381c0b02cab81c0b42cb381c0b72cbb81c0bb2cc381c0c02ccb81c0c52ccb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13503 :=
  Segment.checked (readColumns 128 0x77381c027271b81c0de6e898dcce0700989dee0700989eae07009c9f6e07009c9fee0700a0a08e0700a4a10e0700a4a16e0700a8a1ce0700aca22e0700b4a28e0700b8a2ce0700bca30e0700c4a34e0700cca36e0700d4a38e0700dca3ae0700e4a3ce0700eca3ce0700f4a3ce070100a3ce070108a3ce070114a3ae070120a3ae07012ca38e070138a36e070144a32e070150a2ee070160a2ce070170a28e070180a24e070190a22e0701a0a1ee0701b0a1ce0701c4a18e0701d4a16e0701e8a12e0701fca10e070210a0ce070224a0ae070238a08e07024ca06e070260a02e070274a00e0702889fce0702a09fae0702b49f6e0702cc9f2e0702e49ece0703009e2e0703209d0e0703548000000000000000016a991602485908d1672285a88716ca185bc8417020c5c8e0702089cce0702089d0e07020c9d4e07020c9d8e0702109dae0702149dee0702189e0e07021c9e2e0702249e4e0702289e6e0702309e6e07023c9e8e0702449e8e0702509e8e07025c9e8e0702689e8e0702749e6e0702849e4e0702949e2e0702a49e0e0702b89dce0702cc9d8e0702e49d4e0703009cee0703209c8e07034ca1cfa1883c8622ea189394626e118a381c0de28a381c0db28a381c0d828ab81c0d628ab81c0d328ab81c0d128ab81c0ce28ab81c0cc28ab81c0c928ab81c0c728a381c0c428a381c0c2289b81c0c0289b81c0be289381c0bc288b81c0ba288381c0b8288381c0b6287b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨20,24,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13577 :=
  Segment.checked (readColumns 128 0x86b81c0b3286381c0b1285b81c0b0285381c0ae284381c0ae283381c0ad282381c0ac281381c0ab280381c0aa27f381c0aa27e381c0a927d381c0a927bb81c0a927ab81c0a8279b81c0a8278381c0a8277381c0a8275b81c0a8274b81c0a9273381c0a9271b81c0a92702a85baab16d2b05aaad167ab858eb015e2d05dae0703709f2e070360a04e070354a12e07034ca1ee070348a28e070340a32e07033ca3ce070334a44e070334a4ce070330a54e07032ca5ae07032ca62e07032ca68e07032ca6ce070330a72e070330a76e070334a7ce070334a80e070338a82e07033ca86e070340a88e070348a8ae07034ca8ce070354a8ee070358a8ee070360a8ee070368a8ee070370a8ee070378a8ce11a2b94686ea1a0bbc67ef519e3ec6710219942c64b1b1000000000000075b81c0d827bb81c0cf27f381c0cb282b81c0c8285b81c0c5288381c0c328ab81c0c128db81c0c0290381c0be292b81c0bd295381c0bb297b81c0ba29a381c0b829cb81c0b729eb81c0b52a1381c0b42a3b81c0b22a6381c0b12a8b81c0af2aab81c0ad2acb81c0ab2af381c0aa2b1381c0a82b3381c0a62b4b81c0a42b6b81c0a32b8381c0a12b9b81c0a12bb381c0a02bcb81c09f2be381c09f2bfb81c09f2c0b81c09f2c1b81c09f2c3381c0a02c4381c0a12c5381c0a22c6381c0a32c7381c0a52c7b81c0a72c8b81c0a92c9381c0ac2ca381c0af2cab81c0b22cb381c0b52cbb81c0b92cc381c0be2cc381c0c32ccb81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13448 :=
  Segment.checked (readColumns 128 0x1e2e07009c9d0e07020d06263700985d6e0700989e4e07009c9f0e07009c9fae07009ca04e0700a0a0ce0700a4a12e0700a8a1ae0700aca20e0700b0a26e0700b4a2ae0700bca2ee0700c0a32e0700c8a36e0700d0a38e0700d4a3ae0700e0a3ce0700e8a3ce0700f0a3ce0700f8a3ce070104a3ce07010ca3ce070118a3ae070124a38e070130a36e07013ca34e070148a30e070158a2ee070168a2ae070178a26e070188a24e070198a20e0701a8a1ce0701b8a1ae0701cca16e0701e0a14e0701f0a10e070204a0ee070218a0ce07022ca08e070240a06e070254a04e07026ca00e0702809fee0702949fae0702ac9f8e0702c09f2e0702dc9eee0702f49e6e0703149dae07033c80000000000000000016c9a160a4c5908e167a2c5aa8816d21c5be85171381c084272381c084273381c084274381c084275381c085276381c085276b81c086277b81c088278381c089278b81c08b279381c08c279b81c08f279b81c09127a381c09327a381c09627a381c099279b81c09c279b81c0a0279381c0a4278b81c0a8278381c0ad277381c0b2276b81c0b7275381c0bd274381c0c5272b81c0ce285c0061cf51883b4622e7189388626e0189b81c0dc28a381c0d928a381c0d728a381c0d428a381c0d128a381c0cf28a381c0cc28a381c0ca28a381c0c728a381c0c5289b81c0c3289b81c0c1289381c0bf289381c0bc288b81c0ba288381c0b8287b81c0b7287381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨24,32,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 12909 :=
  Segment.checked (readColumns 128 0x224e0702bca22e0702b8a20e0702b0a1ce0702aca18e0702a8a14e0702a4a10e0702a4a0ae0702a0a06e0702a0a02e0702a09fce07029c9f8e07029c9f2e07029c9eee07029c9e8e07029c9e2e0702a09dce0702a09d8e0702a49d2e0702a49cce0702a89c6e0702ac9c0ac16e2b85aeb0168ac858cb7100077b81c0dc27d381c0da281381c0d8284381c0d6287381c0d4289b81c0d328c381c0d228e381c0d1290b81c0d1292381c0d0294381c0d0295b81c0d0297381c0d0298b81c0d029a381c0d129b381c0d129c381c0d229d381c0d329e381c0d429eb81c0d529fb81c0d62a0381c0d72a0b81c0d82a0b81c0da2a1381c0db2a1381c0dd2a1381c0de2a0b84680e519f3a8678ef19d3d466efc1994106550f10000000004f25853c9314f24453a9014da3c5328e1076b81c0d827bb81c0d227fb81c0ce282b81c0cc285b81c0c9288381c0c728ab81c0c528db81c0c4290381c0c2292b81c0c0295381c0be297b81c0bc299b81c0ba29c381c0b929eb81c0b72a1381c0b52a3b81c0b22a5b81c0b02a8381c0ae2aa381c0ac2acb81c0a92aeb81c0a72b0b81c0a52b2381c0a32b4381c0a12b6381c09f2b7b81c09e2b9381c09d2bab81c09d2bbb81c09d2bd381c09d2beb81c09d2bfb81c09e2c1381c09f2c2381c0a02c3381c0a12c4381c0a32c5381c0a42c5b81c0a62c6b81c0a92c7b81c0ab2c8381c0ae2c8b81c0b12c9381c0b42c9b81c0b82ca381c0bc2cab81c0c12cb381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13296 :=
  Segment.checked (readColumns 128 0x1e8e0700a89d8e0702150a2a36d0a85c4e0700a89d8e0700a89e4e0700a89f0e0700ac9f8e0700aca00e0700b0a08e0700b4a10e0700b8a16e0700bca1ae0700c0a20e0700c8a24e0700cca26e0700d4a2ae0700dca2ce0700e4a2ee0700eca30e0700f4a30e0700fca32e070104a32e070110a32e070118a30e070124a30e070130a2ee07013ca2ce070148a2ae070154a26e070164a22e070170a20e070180a1ce070190a18e0701a0a16e0701b4a12e0701c4a10e0701d8a0ce0701e8a0ae0701fca08e070210a06e070224a04e070238a00e07024c9fee0702609fce0702749fae0702889f8e07029c9f6e0702b09f4e0702c89f0e0702dc9eae0702f49e4e0703109dce0703309c6e0703688000000000000000017698162a485988e16922c5b08916ea1c5c086172381c085273381c084274381c084275381c084276381c085277381c086277b81c087278b81c088279381c089279b81c08b27a381c08c27ab81c08e27ab81c09127b381c09327b381c09627b381c09927ab81c09c27ab81c09f27a381c0a3279381c0a7278b81c0ac277b81c0b0276381c0b6275381c0bc273b81c0c2272b81c0cb27035c626fc18a3d462aeb18b38c62ee018c381c0dc28c381c0d828cb81c0d528cb81c0d228cb81c0cf28cb81c0cd28cb81c0ca28cb81c0c728cb81c0c528cb81c0c228c381c0c028c381c0bd28bb81c0bb28bb81c0b928b381c0b728ab81c0b528a381c0b3289b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨24,28,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13499 :=
  Segment.checked (readColumns 128 0x21ce0702cca1ae0702c4a16e0702c0a12e0702bca0ee0702b8a0ae0702b4a06e0702b4a02e0702b09fee0702b09fae0702ac9f6e0702ac9f0e0702ac9ece0702ac9e6e0702ac9e2e0702ac9dce0702ac9d8e0702ac9d2e0702b09cee0702b09c8e0702b49c0ad16f2b85b6b016bac45a4b31662d8401cae0703789eae0703649fce070358a0ae070354a18e07034ca24e070348a2ee070344a36e070340a40e07033ca48e07033ca50e07033ca56e07033ca5ce07033ca62e07033ca68e07033ca6ee070340a72e070344a76e070344a7ae070348a7ee07034ca80e070350a82e070354a84e07035ca86e070360a88e070364a88e07036ca88e070374a88e01a1b88684e61a0bac67ef019e3d8672fc19ac1065d0e1005127054c97153a50550921542405508e15423054e8b15322854889151a205428714f21853487179b81c0d227e381c0cd281b81c0ca285381c0c7287b81c0c528ab81c0c328d381c0c128fb81c0bf292b81c0be295381c0bc297b81c0ba29a381c0b829cb81c0b629f381c0b52a1381c0b32a3b81c0b12a6381c0af2a8381c0ad2aab81c0ab2acb81c0a82aeb81c0a62b0b81c0a42b2b81c0a22b4b81c0a02b6b81c09e2b8381c09d2b9b81c09c2bb381c09b2bcb81c09b2be381c09b2bf381c09b2c0b81c09b2c1b81c09c2c3381c09d2c4381c09e2c5381c09f2c6381c0a02c7381c0a22c7b81c0a42c8b81c0a72c9381c0a92ca381c0ac2cab81c0af2cb381c0b32cbb81c0b72cc381c0bb2cc381c0c02ccb81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 13795 :=
  Segment.checked (readColumns 128 0x7a381c027276b81c0844209cdb826174381c027277b81c02727ab81c02727db81c02827fb81c028281b81c029283b81c02a285381c02b286b81c02c288381c02d289381c02f28a381c03028b381c03228c381c03428cb81c03628d381c03828d381c03a28db81c03c28db81c03e28db81c04128d381c04328d381c04628cb81c04928c381c04c28bb81c04f28b381c05228ab81c056289b81c059289381c05d288381c061287b81c065287381c06a286381c06e285b81c073285381c077284b81c07c284381c081283b81c086283381c08b282b81c090282381c095281b81c09a281381c0a0280381c0a527fb81c0aa27f381c0af27e381c0b527cb81c0bb27b381c0c2278b81c0cb272b81c0da200000000000000005ca585849016522c5a08816aa185b68416fa0c5c4e0702089cae0702049cee0702049d4e0702049d8e0702049dce0702089dee07020c9e2e0702109e6e0702149e8e0702189eae0702209ece0702289eee0702309eee0702389f0e0702449f0e0702509f0e07025c9f0e0702689eee0702789ece0702849eae0702989e6e0702a89e2e0702bc9dee0702d09d8e0702e89d2e0703049cce070328a230071381c0d638a3d462aec18b39462ce118bb81c0de28bb81c0db28bb81c0d828c381c0d528c381c0d228c381c0d028bb81c0cd28bb81c0cb28bb81c0c828bb81c0c628b381c0c428ab81c0c228ab81c0bf28a381c0bd289b81c0bb289381c0b9289381c0b8288b81c0b6287b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)

def b16 : Box := ⟨28,32,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 128 13519 :=
  Segment.checked (readColumns 128 0x21ce0702cca1ae0702c4a18e0702c0a14e0702bca10e0702b8a0ce0702b4a08e0702b0a04e0702b0a00e0702ac9fce0702ac9f6e0702a89f2e0702a89eee0702a89e8e0702a89e4e0702a89dee0702a89dae0702a89d4e0702ac9d0e0702ac9cae0702b09c4e0702b09c0ad16e2b85b2af16a2c459eb31632dc401e0e0703689f6e07035ca06e070354a14e07034ca20e070348a2ae070344a34e070340a3ce07033ca46e07033ca4ee070338a54e070338a5ce070338a62e070338a68e07033ca6ce07033ca72e070340a76e070340a7ae070344a7ee070348a82e07034ca84e070350a86e070354a88e07035ca8ae070360a8ce070368a8ce07036ca8ce070374a8ae01a2388686e71a13b0680f119ebdc674fd19b41465d0f10005225c54a9415324854c9015323854c8c152a2c5488a1512245428814f21c53887177381c0d627cb81c0cf280381c0cb283b81c0c8286b81c0c6289381c0c428c381c0c228eb81c0c0291381c0be293b81c0bc296381c0bb298b81c0b929b381c0b729db81c0b52a0381c0b32a2b81c0b22a4b81c0b02a7381c0ae2a9b81c0ac2abb81c0a92adb81c0a72afb81c0a52b1b81c0a32b3b81c0a12b5b81c09f2b7381c09e2b8b81c09d2bab81c09c2bbb81c09b2bd381c09b2beb81c09b2c0381c09b2c1381c09b2c2381c09c2c3b81c09d2c4b81c09e2c5b81c0a02c6b81c0a12c7381c0a32c8381c0a62c9381c0a82c9b81c0ab2ca381c0ae2cab81c0b12cb381c0b52cbb81c0b92cc381c0be2ccb81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c128 : Segment b16 128 256 13752 :=
  Segment.checked (readColumns 128 0x1eee07009c9e0e0702110827373381c0d56ab2592b25920d0626671b81c026276381c027279b81c02727c381c02727eb81c028280b81c029282b81c029284b81c02a286381c02b287b81c02d288b81c02e289b81c02f28ab81c03128bb81c03328c381c03528cb81c03728d381c03928db81c03b28db81c03d28db81c03f28db81c04228d381c04528d381c04728cb81c04a28c381c04d28bb81c05128b381c05428a381c058289b81c05b288b81c05f288381c063287381c068286b81c06c286381c070285381c075284b81c07a284381c07f283b81c084283381c089282b81c08e282381c093281b81c098281381c09d280b81c0a227fb81c0a727f381c0ad27e381c0b227d381c0b827bb81c0bf279b81c0c7275b81c0d22000000000000000005d25c586911652305a28916b21c5b6851702105c6e07020c9cae0702089d0e0702089d4e0702089d8e07020c9dce07020c9e0e0702109e2e0702149e6e07021c9e8e0702209eae0702289ece0702309eee0702389eee0702449eee07024c9eee0702589eee0702649eee0702749ece0702809eae0702909e6e0702a49e4e0702b49dee0702c89dae0702e09d4e0702fc9d0e0703189c8e070344a26f818a3bc62ae718b38862ce018b381c0dc28bb81c0d928bb81c0d628bb81c0d328bb81c0d128bb81c0ce28bb81c0cb28bb81c0c928b381c0c728b381c0c428ab81c0c228ab81c0c028a381c0be289b81c0bc289381c0ba289381c0b8288b81c0b6288381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish (Segment.join b16c0 b16c128 (by decide) (by decide)) (by decide)

def b17 : Box := ⟨24,32,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 128 13222 :=
  Segment.checked (readColumns 128 0x222e0702c0a20e0702b8a1ee0702b0a1ce0702aca1ae0702a8a16e0702a0a12e0702a0a0ee07029ca0ae070298a04e070298a00e0702949fce0702949f6e0702949f2e0702909ece0702909e8e0702909e2e0702949dce0702949d6e0702949d0e0702989cce0702989c6e07029c9c0a816daa45acaa167ab058aaf10078381c0dd27d381c0da281381c0d7284b81c0d5287b81c0d328a381c0d228cb81c0d028f381c0cf291381c0ce293381c0cd295381c0cd296b81c0cc298381c0cc299b81c0cc29b381c0cc29c381c0cd29db81c0cd29eb81c0ce29fb81c0cf2a0b81c0d02a1381c0d12a1b81c0d22a2b81c0d32a2b81c0d52a3381c0d62a3b81c0d82a3b81c0da2a3381c0dc2a3381c0de2a2b80688e51a13a8680ef19f3d4674fb19b40c6610c10000000000000076b81c0d727bb81c0d127f381c0cd282381c0ca284b81c0c8287381c0c6289b81c0c528c381c0c328eb81c0c2291381c0c0293b81c0bf296381c0bd298381c0bc29ab81c0ba29d381c0b929fb81c0b72a2381c0b52a4b81c0b32a6b81c0b22a9381c0b02ab381c0ae2adb81c0ac2afb81c0aa2b1b81c0a82b3381c0a62b5381c0a42b6b81c0a32b8381c0a22b9b81c0a22bb381c0a12bcb81c0a12bdb81c0a12bf381c0a12c0381c0a22c1b81c0a32c2b81c0a42c3b81c0a52c4b81c0a62c5381c0a82c6381c0aa2c7381c0ac2c7b81c0af2c8381c0b22c9381c0b52c9b81c0b92ca381c0bd2ca381c0c12cab81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c128 : Segment b17 128 256 12942 :=
  Segment.checked (readColumns 128 0x7a381c02a276381c085428a8db42a171381c02a276381c02a279381c02a27c381c02a27eb81c02b280b81c02c282b81c02c284b81c02d286381c02e287b81c030288b81c031289b81c03228b381c03428bb81c03628cb81c03828d381c03928db81c03c28e381c03e28e381c04028eb81c04228eb81c04528eb81c04828e381c04a28e381c04d28db81c05028d381c05328c381c05728b381c05a28a381c05e289381c062288381c066287381c06a286381c06f285b81c073284b81c078283b81c07d283381c082282381c086281b81c08b280b81c090280381c09527f381c09a27eb81c0a027e381c0a527d381c0aa27c381c0b027b381c0b627a381c0bc278b81c0c3276b81c0cb271b81c0da200000000000000000005ca74588961662485a48f16c2345ba8b1702285c6e0702249cae0702249cee0702249d2e0702289d4e0702289d8e07022c9dae0702309dce0702389dee07023c9e0e0702449e0e07024c9e2e0702549e2e0702609e2e07026c9e2e0702789e2e0702849e0e0702949dee0702a49dce0702b49dae0702c49d6e0702dc9d2e0702f09cee07030c9c8e07032c9c0d710863e861cef18839c622e1189381c0de289b81c0db28a381c0d828ab81c0d528ab81c0d228ab81c0cf28b381c0cc28b381c0c928b381c0c728b381c0c428b381c0c228ab81c0bf28ab81c0bd28ab81c0ba28a381c0b828a381c0b6289b81c0b4289381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish (Segment.join b17c0 b17c128 (by decide) (by decide)) (by decide)

def b18 : Box := ⟨24,28,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 128 13609 :=
  Segment.checked (readColumns 128 0x86b81c0b3286381c0b2285b81c0b0285381c0af284381c0ad283b81c0ac282b81c0ac281b81c0ab280b81c0aa27fb81c0a927e381c0a927d381c0a827c381c0a827b381c0a8279b81c0a8278b81c0a7277381c0a7276381c0a8274b81c0a8273b81c0a8272381c0a8271381c0a926faa85b6aa16baac5a4ad1652b8582b11733805eae0703649fee070358a0ce070350a1ae070348a24e070340a30e07033ca3ae070338a42e070334a4ae070330a52e07032ca5ae07032ca60e07032ca66e07032ca6ce07032ca72e07032ca76e070330a7ce070330a80e070334a82e070338a86e07033ca8ae070340a8ce070348a8ee07034ca90e070354a90e070358a92e070360a92e070368a90e070370a90e070378a8ee21a3398688eb1a13c0680f619ebf067303199c306491e1000000000000079b81c0d227db81c0cc281381c0c9284381c0c6287381c0c4289b81c0c228c381c0c028eb81c0bf291381c0bd293b81c0bc296381c0ba298b81c0b929b381c0b829db81c0b62a0381c0b52a2b81c0b32a4b81c0b12a7381c0b02a9b81c0ae2abb81c0ac2adb81c0ab2b0381c0a92b1b81c0a72b3b81c0a52b5b81c0a32b7381c0a22b9381c0a12bab81c0a02bc381c0a02bd381c09f2beb81c09f2c0381c09f2c1381c09f2c2381c0a02c3b81c0a02c4b81c0a12c5b81c0a32c6b81c0a42c7381c0a62c8381c0a82c9381c0ab2c9b81c0ad2ca381c0b02cab81c0b42cb381c0b82cbb81c0bc2cc381c0c02ccb81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c128 : Segment b18 128 256 13402 :=
  Segment.checked (readColumns 128 0x7a381c027276381c0844209cdb826174381c026278381c02627b381c02727db81c027280381c028282381c029284381c029285b81c02a287381c02b288b81c02d28a381c02e28b381c02f28c381c03128d381c03328db81c03528e381c03628eb81c03928f381c03b28f381c03d28fb81c04028f381c04228f381c04528f381c04828eb81c04a28e381c04d28db81c05128cb81c05428bb81c05828b381c05c28a381c060289381c064288b81c068287b81c06c286b81c071286381c075285381c07a284b81c07f283b81c084283381c089282b81c08e281b81c093281381c098280b81c09d27fb81c0a327f381c0a827e381c0ae27d381c0b427c381c0ba27ab81c0c1278381c0ca272381c0da20000000000000000005c26c58494164a3c5a08c16b2285b68816fa1c5c4e0702189c8e0702149cee0702149d0e0702189d4e0702189d8e07021c9dae0702209dee0702249e0e07022c9e2e0702349e4e0702389e4e0702449e6e07024c9e6e0702589e6e0702649e6e0702709e6e07027c9e4e07028c9e2e07029c9e0e0702ac9dee0702c09dae0702d49d6e0702ec9d2e0703089cce0703289c6e07035ca1af9187bc0620e8188b90624e0189381c0dd289b81c0da289b81c0d828a381c0d528a381c0d228a381c0d028a381c0cd28a381c0cb28a381c0c8289b81c0c6289b81c0c4289b81c0c1289381c0bf288b81c0bd288b81c0bb288381c0b9287b81c0b7287381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish (Segment.join b18c0 b18c128 (by decide) (by decide)) (by decide)

def b19 : Box := ⟨28,32,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c0 : Segment b19 0 128 13636 :=
  Segment.checked (readColumns 128 0x86b81c0b4286381c0b2285b81c0b0285381c0af284381c0ae283b81c0ac282b81c0ab281b81c0ab280b81c0aa27fb81c0a927eb81c0a927db81c0a827cb81c0a827b381c0a727a381c0a7279381c0a7277b81c0a7276b81c0a7275381c0a7274381c0a7272b81c0a8271381c0a82702a45b8a916caa85a8ab166ab458aaf15cad05e0e07036c9f6e07035ca06e070354a14e07034ca20e070344a2ce07033ca36e070338a40e070334a48e070330a50e07032ca58e07032ca5ee070328a64e070328a6ce070328a70e07032ca76e07032ca7ae070330a80e070330a84e070334a86e070338a8ae07033ca8ce070340a90e070348a92e07034ca92e070354a94e07035ca94e070360a94e070368a94e070374a92e01a438868ee71a2bb0686f11a0bdc67cfd19cc106670d1000000000000077381c0d527c381c0ce27fb81c0ca283381c0c7285b81c0c5288381c0c328ab81c0c128d381c0bf28fb81c0be292381c0bc294b81c0bb297381c0ba299b81c0b829c381c0b729eb81c0b52a1381c0b42a3b81c0b22a6381c0b02a8381c0af2aab81c0ad2acb81c0ab2aeb81c0aa2b0b81c0a82b2b81c0a62b4b81c0a42b6b81c0a32b8381c0a22b9b81c0a12bb381c0a02bcb81c09f2be381c09f2bf381c09f2c0b81c09f2c1b81c09f2c2b81c0a02c4381c0a12c5381c0a22c6381c0a42c6b81c0a52c7b81c0a72c8b81c0aa2c9381c0ac2c9b81c0af2cab81c0b22cb381c0b62cbb81c0ba2cbb81c0be2cc381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b19c128 : Segment b19 128 256 13390 :=
  Segment.checked (readColumns 128 0x1eee07009c9e0e0702110827373381c0d56ab2592b2592110827671b81c026276381c026279b81c02727cb81c02727f381c028281381c028283381c029285381c02a286b81c02b288381c02c289b81c02d28ab81c02f28bb81c03028cb81c03228db81c03428e381c03528eb81c03828f381c03a28f381c03c28fb81c03e28fb81c04128f381c04328f381c04628eb81c04928eb81c04c28e381c04f28d381c05228c381c05628bb81c05a28ab81c05e289b81c062289381c066288381c06a287381c06e286b81c073285b81c078285381c07c284381c081283b81c086282b81c08b282381c090281b81c095280b81c09b280381c0a027f381c0a527eb81c0ab27db81c0b127cb81c0b727b381c0be279381c0c6275b81c0d1200000000000000000005ca6c586941652405a28d16b22c5b6891702205c6e07021c9cae07021c9cee07021c9d2e07021c9d4e0702209d8e0702249dae0702289dee07022c9e0e0702349e2e07023c9e2e0702449e4e07024c9e6e0702549e6e0702609e6e07026c9e6e0702789e4e0702889e2e0702989e0e0702a89dee0702b89dce0702cc9d8e0702e49d4e0702fc9cee07031c9c8e070344a16fc186bcc61eeb188394622e1188b81c0de289381c0db289381c0d8289b81c0d6289b81c0d3289b81c0d0289b81c0ce289b81c0cb289b81c0c9289b81c0c7289b81c0c4289381c0c2289381c0c0288b81c0be288b81c0bb288381c0b9287b81c0b7287381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b19_ok : Covered b19 := finish (Segment.join b19c0 b19c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨16,32,224,256,77824,98304⟩ := (cutF 88064 (cutA 24 (cutB 240 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutB 240 (cutF 82944 b4_ok b5_ok) (cutF 82944 b6_ok b7_ok))) (cutA 24 (cutB 240 (cutF 93184 b8_ok (cutA 20 b9_ok b10_ok)) (cutF 93184 b11_ok (cutA 20 b12_ok b13_ok))) (cutB 240 (cutF 93184 b14_ok (cutA 28 b15_ok b16_ok)) (cutF 93184 b17_ok (cutA 28 b18_ok b19_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
