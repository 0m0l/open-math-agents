import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
def b0 : Box := ⟨64,72,192,208,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13272 :=
  Segment.checked (readColumns 128 0x8bb81c0af28b381c0ad28ab81c0ab28a381c0aa289381c0a9288b81c0a7287b81c0a6286b81c0a5285b81c0a5284b81c0a4283381c0a3282381c0a3280b81c0a327fb81c0a327e381c0a327cb81c0a327bb81c0a327a381c0a3278b81c0a4277381c0a5275b81c0a6274381c0a7272b81c0a8271b81c0a926faac5b6ad16b2c059eb410000077b81c0dc27cb81c0da280381c0d8283b81c0d6286b81c0d5289381c0d428bb81c0d328db81c0d328fb81c0d2291b81c0d2293b81c0d2295381c0d2296b81c0d2298381c0d3299b81c0d329ab81c0d429c381c0d529d381c0d529e381c0d629f381c0d729fb81c0d82a0381c0d92a0b81c0da2a1381c0db2a1b81c0dc2a1b81c0dd2a1b80684e01a1390680e919fbb8678f454274a72fc58258a69045aa44a59105c2389748b15da245788715e2145788315e2085768015d1fc5727e15c1f456c7c1599ec5627a1571e4556791531e05d6e0703693e7a37ab81c0d54b9f0df6e0703491a80380b81c0d0283b81c0cd286381c0cb288381c0c928ab81c0c728d381c0c528fb81c0c2292381c0c0294381c0be296b81c0bb299381c0b829bb81c0b629db81c0b32a0381c0b02a2b81c0ad2a4b81c0ab2a7381c0a82a9381c0a42abb81c0a12adb81c09f2afb81c09c2b1381c09a2b3381c0982b4b81c0972b6381c0972b7b81c0972b9381c0972bab81c0972bc381c0982bd381c0992be381c09a2bfb81c09b2c0b81c09d2c1b81c09e2c2b81c0a02c3b81c0a32c4381c0a52c5381c0a82c5b81c0ab2c6b81c0ae2c7381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13364 :=
  Segment.checked (readColumns 128 0x216e0700c4a0ce0700c0a02e0700c09f8e070221102f37ab81c0b45a221102f476b81c0ca652d16887438b95ac2e1700b85d2e0700b89dee0700bc9e8e0700bc9f2e0700c09fae0700c0a00e0700c4a08e0700c8a0ce0700cca12e0700d4a16e0700d8a1ae0700dca1ee0700e4a20e0700eca22e0700f4a24e0700fca24e070104a26e07010ca26e070114a24e070120a24e070128a22e070134a22e070140a20e07014ca1ee070158a1ae070164a18e070170a14e070180a10e070190a0ee0701a0a0ae0701b0a08e0701c4a04e0701d4a02e0701e8a00e0701fc9fee0702109fce0702249fae0702389f8e07024c9f6e0702609f4e0702749f4e0702889f2e07029c9f0e0702b09eee0702c49ece0702d89eae0702ec9e6e0703009e2e07031c9dae0703389c6e07036c80000000000000000017ca3164a6c5a29616ba4c5ba901702385c8e0702349cee0702309d2e0702309d8e0702309dce0702309e0e0702309e4e0702349e8e0702389eae07023c9eee0702409f0e0702489f2e0702509f4e0702589f6e0702609f6e0702689f8e0702749f6e0702809f6e07028c9f2e07029c9f0e0702ac9eae0702bc9e4e0702cc9dee0702e09d8e0702f89d0e0703109c8e070330a2eff70360a34f418dbac636e018db81c0dc28e381c0d828e381c0d528e381c0d128e381c0ce28eb81c0cb28eb81c0c828e381c0c528e381c0c228e381c0bf28e381c0bd28db81c0ba28db81c0b828d381c0b528cb81c0b328c381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨64,72,208,224,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13908 :=
  Segment.checked (readColumns 128 0x8cb81c0ae28cb81c0ac28c381c0aa28b381c0a828ab81c0a628a381c0a4289b81c0a3288b81c0a1287b81c0a0286b81c09f285b81c09e284b81c09e283b81c09d282381c09d281381c09c27fb81c09c27e381c09c27d381c09c27bb81c09c27a381c09c278b81c09c277381c09d276381c09d274b81c09e273381c09e271b81c09f26fa805b6a216b28c59ea516329c57ca91078381c0dc27d381c0d9281381c0d7284b81c0d5287b81c0d328a381c0d228cb81c0d028f381c0cf291381c0ce293381c0ce295381c0ce296b81c0cd298381c0cd299b81c0ce29b381c0ce29cb81c0ce29db81c0cf29eb81c0d029fb81c0d12a0b81c0d22a1b81c0d32a2381c0d42a3381c0d52a3b81c0d62a4381c0d72a4381c0d92a4381c0da2a4381c0dc2a4381c0de2a3b8068ce31a2b9c686ec1a0bc467ef719dbf466d06197c41429f25525455a91157a385628b158a2456287158a145628315820855e801569fc5567e1541f45d8e070365447d37b381c0d34d9fcdfae0703412881381381c0cd284381c0cb286b81c0c9289381c0c728bb81c0c528db81c0c3290381c0c1292b81c0bf295381c0bc297b81c0ba29a381c0b729c381c0b529eb81c0b22a1381c0af2a3381c0ac2a5b81c0a92a7b81c0a62a9b81c0a32abb81c0a02adb81c09c2afb81c0992b1b81c0972b3381c0952b5381c0952b6381c0942b7b81c0952b9381c0952bab81c0962bbb81c0962bd381c0972be381c0992bf381c09a2c0b81c09c2c1b81c09e2c2381c0a02c3381c0a22c4381c0a52c4b81c0a72c5b81c0aa2c6381c0ae2c6b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13503 :=
  Segment.checked (readColumns 128 0x216e0700c8a0ce0700c4a02e0700c09f8e070221102f37ab81c0b45a221102f476b81c0ca652d16887438b95ae2e1700b85d2e0700b89e0e0700b89eae0700bc9f4e0700bc9fce0700c0a04e0700c0a0ce0700c4a12e0700c8a18e0700d0a1ce0700d4a22e0700d8a26e0700e0a2ae0700e4a2ce0700eca30e0700f4a32e0700fca34e070104a34e07010ca34e070118a34e070120a34e07012ca34e070134a32e070140a30e07014ca2ee070158a2ae070164a26e070174a22e070184a1ee070190a1ae0701a0a16e0701b0a12e0701c4a0ee0701d4a0ae0701e4a08e0701f8a04e07020ca02e0702209fee0702309fce0702449fae0702589f8e07026c9f6e0702809f4e0702989f2e0702ac9eee0702c09ece0702d89e8e0702f09e2e07030c9dae07032c9c6e07036880000000000000000000184a116626c5a69716ca505bc92171381c091272b81c090273b81c090274b81c08f275b81c090276b81c090277b81c091278b81c092279b81c09327a381c09427ab81c09627b381c09827bb81c09a27c381c09c27c381c09f27c381c0a127c381c0a427bb81c0a827ab81c0ab279b81c0af278b81c0b4277381c0b9275b81c0be274381c0c5288c1dc8e070330e2efc70360a34f318dba8636e018e381c0dc28e381c0d828e381c0d528eb81c0d128eb81c0ce28eb81c0ca28eb81c0c728eb81c0c428eb81c0c128eb81c0bf28eb81c0bc28eb81c0b928e381c0b728e381c0b428db81c0b228d381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨64,72,208,224,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13776 :=
  Segment.checked (readColumns 128 0x8b381c0b028ab81c0ae28a381c0ac289b81c0aa289381c0a9288b81c0a7288381c0a5287381c0a4286381c0a3285381c0a2284381c0a1283381c0a1281b81c0a0280b81c0a027f381c0a027e381c09f27cb81c09f27b381c09f27a381c09f278b81c0a0277381c0a0275b81c0a0274381c0a1272b81c0a2271b81c0a32702905b8a516ba985a2a8164aac57eaf10078381c0dc27db81c0d9281b81c0d7285381c0d5288381c0d328ab81c0d228d381c0d128fb81c0d0291b81c0cf293b81c0cf295b81c0ce297381c0ce299381c0ce29ab81c0ce29bb81c0cf29d381c0cf29eb81c0d029fb81c0d02a0b81c0d12a1b81c0d22a2b81c0d32a3381c0d42a3b81c0d52a4381c0d72a4b81c0d82a5381c0d92a5381c0db2a5381c0dc2a5381c0de2a4b80690e31a3ba068aed1a1bc8682f719f3f8673061994414e96255a4455a8e157a2c5608915821c56085157a0c55e821572005587f1559f85527d1531f05dae0703613e7d37b381c0d24c1fcdfae07033d1e82381b81c0cc284b81c0ca287381c0c8289b81c0c628c381c0c428e381c0c2290b81c0c0293381c0be295b81c0bb298381c0b929ab81c0b729d381c0b429f381c0b22a1b81c0af2a4381c0ad2a6381c0aa2a8b81c0a72aab81c0a42acb81c0a12aeb81c09f2b0b81c09c2b2b81c0992b4381c0982b5b81c0972b7381c0972b8b81c0972ba381c0972bbb81c0972bcb81c0982be381c0992bf381c09a2c0b81c09b2c1b81c09d2c2b81c09e2c3b81c0a02c4381c0a22c5381c0a52c6381c0a82c6b81c0aa2c7b81c0ae2c8381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13465 :=
  Segment.checked (readColumns 128 0x216e0700bca0ce0700b8a02e0700b49f8e07021d0e2d37ab81c0b359a190c2c476b81c0ca652cd6686430b15ae2b1700ac5d2e0700ac9dee0700b09eae0700b09f4e0700b49fce0700b4a04e0700b8a0ae0700bca10e0700c0a16e0700c4a1ce0700cca20e0700d0a24e0700d4a28e0700dca2ae0700e4a2ce0700eca2ee0700f4a30e0700fca30e070104a32e07010ca32e070118a30e070120a30e07012ca2ee070138a2ce070144a2ae070150a26e07015ca22e07016ca20e07017ca1ce070188a18e070198a14e0701aca12e0701bca0ee0701cca0ae0701e0a08e0701f0a06e070204a02e070218a00e07022c9fee0702409fce0702549fae0702689f8e07027c9f6e0702909f4e0702a89f2e0702bc9eee0702d49eae0702ec9e4e0703089dce07032c9c6e07036880000000000000000000180a116526c5a29716ba505ba911702405c8e07023c9cce07023c9d0e07023c9d6e07023c9dae07023c9dce0702409e0e0702449e4e0702489e6e07024c9e8e0702549eae07025c9ece0702649eee07026c9eee0702789eee0702849ece0702909eae07029c9e8e0702ac9e4e0702bc9e0e0702cc9dae0702e09d6e0702f89cee0703109c8e070330a26ff70360a2ef418bbb0630e218c381c0de28cb81c0da28cb81c0d628d381c0d328d381c0cf28d381c0cc28d381c0c928d381c0c628d381c0c328d381c0c128d381c0be28cb81c0bc28cb81c0b928c381c0b728c381c0b428bb81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨64,72,192,208,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13020 :=
  Segment.checked (readColumns 128 0x220e0702d0a1ee0702cca1ce0702c4a1ae0702c0a16e0702b8a12e0702b4a10e0702b0a0ce0702b0a06e0702aca02e0702ac9fee0702a89f8e0702a89f4e0702a89eee0702a89e8e0702a89e4e0702ac9dee0702ac9d8e0702b09d2e0702b49cce0702b89c6e0702bc9c0b116e2cc5b0b61692e858ec31000000077b81c0dc27d381c0d9281381c0d7284381c0d6287381c0d528a381c0d428cb81c0d328eb81c0d3291381c0d3293381c0d3294b81c0d3296b81c0d3298381c0d3299b81c0d429b381c0d429cb81c0d529db81c0d529eb81c0d629fb81c0d72a0b81c0d82a1b81c0d92a2381c0da2a2b81c0db2a3381c0dc2a3b81c0dd2a3b81c0de2a3b8068ee11a339468aea1a1bbd58952a0bd5629029f3ed688d29d40d6e8a29a435728825d2145768415da085768115d1fc5727e15c1f456e7c15a9ec5687a1589e455e791561e0552781531dc54278176381c0d94c9e4dece0703511e7d37eb81c0d0281b81c0ce284381c0cb286b81c0c9289381c0c728bb81c0c528e381c0c3290b81c0c1293381c0be295381c0bc297b81c0ba29a381c0b729cb81c0b529f381c0b32a1b81c0b12a3b81c0ae2a6381c0ac2a8b81c0a92aab81c0a72ad381c0a42af381c0a22b1381c0a02b3381c09e2b5381c09c2b6b81c09b2b8381c09b2b9b81c09a2bb381c09a2bcb81c09a2be381c09b2bf381c09b2c0b81c09c2c1b81c09d2c2b81c09e2c3b81c0a02c4b81c0a22c5b81c0a42c6b81c0a62c7381c0a82c8381c0ab2c8b81c0ae2c9381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13313 :=
  Segment.checked (readColumns 128 0x216e0700b4a0ce0700b0a02e0702190c2b37e381c085428a8deae0702cd6685428a91dae070355aaca652cd6685428a99ac291700a45d0e0700a89dce0700a89e8e0700a89f0e0700ac9f8e0700b09fee0700b0a06e0700b4a0ae0700bca10e0700c0a14e0700c4a16e0700cca1ae0700d0a1ce0700d8a1ee0700e0a20e0700e8a20e0700f0a20e0700f8a20e070104a20e07010ca1ee070118a1ee070120a1ce07012ca1ae070138a18e070144a16e070154a14e070160a12e070170a0ee070180a0ce070190a0ae0701a0a08e0701b4a06e0701c8a04e0701d8a02e0701eca00e070200a00e0702189fee07022c9fce0702409fce0702549fae0702689fae0702809f8e0702949f6e0702a89f6e0702bc9f2e0702d09f0e0702e49ece0702fc9e6e0703149dce0703349c6e07036880000000000000000016aa6161a6c59896169a485b28f16f2345c4e07022c9cae0702289cee0702289d4e0702289d8e0702289dce07022c9e0e07022c9e4e0702309e6e0702349eae07023c9ece0702409eee0702489f0e0702509f2e0702589f2e0702649f2e07026c9f2e0702789f0e0702889eee0702949eae0702a49e6e0702b49e2e0702c89dce0702dc9d6e0702f49d0e0703109c8e0703309c0d8189be0626f018a394628e018ab81c0db28ab81c0d828b381c0d428b381c0d128b381c0ce28b381c0cb28b381c0c928ab81c0c628ab81c0c328ab81c0c128a381c0bf28a381c0bc289b81c0ba289381c0b8288b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨64,72,208,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13639 :=
  Segment.checked (readColumns 128 0x226e0702cca24e0702c4a22e0702bca20e0702b4a1ee0702aca1ae0702a8a18e0702a0a14e07029ca10e070298a0ce070294a08e070294a04e070290a00e0702909fae07028c9f6e07028c9f0e07028c9ece07028c9e6e07028c9e0e07028c9dae0702909d6e0702909d0e0702949cae0702949c4e0702989bea716daa45aeaa1692b4594b015f2dc4001e2e0703709f6e070360a08e070358a14e070354a22e07034ca2ce070348a36e070344a40e070340a48e07033ca50e07033ca58e07033ca60e07033ca66e07033ca6ce07033ca72e07033ca78e070340a7ce070340a80e070344a86e070348a8ae07034ca8ce070350a90e070354a92e070358a94e07035ca96e070360a98e070368a98e07036ca98e070374a98e070378a96e01a5390692e91a43b468cf21a1be0680fe19e4194a9629b43d5291293c85588e256a2c55c88157a1855e8515720c55c82156a005587f1551f85507d1531f05467c176b81c0d84e1f4deee070345287f37f381c0ce282381c0cb285381c0c9287b81c0c728a381c0c428cb81c0c228eb81c0c0291381c0be293b81c0bc296381c0ba298b81c0b829b381c0b629db81c0b42a0381c0b22a2381c0af2a4b81c0ad2a7381c0aa2a9381c0a82abb81c0a52adb81c0a32afb81c0a02b1b81c09e2b3b81c09b2b5381c09a2b6b81c0992b8381c0992b9b81c0982bb381c0982bcb81c0992be381c0992bf381c09a2c0381c09b2c1b81c09c2c2b81c09d2c3b81c09f2c4b81c0a12c5b81c0a32c6381c0a52c7381c0a82c7b81c0ab2c8b81c0ae2c9381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13442 :=
  Segment.checked (readColumns 128 0x216e0700b4a0ce0700b0a02e0702190c2b37e381c085428a8deae0702cd6685428a91dae07032994b359a150a2956b0a45c029174b81c029277b81c02927a381c02a27cb81c02a27eb81c02b280b81c02c282b81c02d284381c02e285b81c02f286b81c030287b81c032288b81c033289b81c03528a381c03728ab81c03828b381c03a28bb81c03d28bb81c03f28bb81c04128bb81c04428bb81c04628b381c04928ab81c04c28ab81c04f28a381c052289381c055288381c059287b81c05d286b81c060285b81c064285381c069284b81c06d283b81c071283381c076282b81c07b281b81c07f281381c084280b81c089280381c08e27fb81c09327fb81c09927f381c09e27eb81c0a327e381c0a927d381c0ae27cb81c0b427bb81c0ba279b81c0c1277381c0ca271b81c0da2000000000000000000005ea845909a167a585aa9316da445c08f171b81c08e272b81c08e274381c08e275381c08e276381c08e277381c08f277b81c090278b81c091279381c092279b81c09427a381c09627ab81c09827ab81c09a27b381c09d27b381c0a027ab81c0a327a381c0a6279b81c0aa278b81c0ae277b81c0b3276b81c0b8275381c0bd273b81c0c4272381c0cc286c0dc0d7289bd8628ef18a39462ae018ab81c0db28b381c0d828b381c0d428b381c0d128bb81c0ce28bb81c0cb28bb81c0c828bb81c0c628b381c0c328b381c0c028b381c0be28ab81c0bb28ab81c0b928a381c0b7289b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨64,72,208,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13519 :=
  Segment.checked (readColumns 128 0x21ee0702d8a1ce0702d0a1ae0702c8a18e0702c0a16e0702b8a14e0702b4a10e0702aca0ee0702a8a0ae0702a4a06e0702a4a02e0702a09fce07029c9f8e07029c9f2e07029c9eee07029c9e8e07029c9e4e07029c9dee07029c9d8e07029c9d4e0702a09cee0702a49c8e0702a49c0aa16f2b05b4ad16b2bc5a2b1164ad4400001e2e07036c9f8e070360a08e070358a16e070350a22e07034ca2ee070348a38e070344a42e070340a4ae070340a52e070340a5ae07033ca62e07033ca68e07033ca6ee070340a74e070340a7ae070344a80e070344a84e070348a88e07034ca8ce07034ca90e070350a94e070354a96e070358a98e07035ca9ae070364a9ce070368a9ce07036ca9ce070374a9ce01a6b84698e51a5ba4694ee1a43cc68af81a13fd489529f419509029cc3d548d297475588a256a2055c8615721055c83156a04558801559fc5547e1541f454c7c1521ec5407b176b81c0d74c9f4df0e070345208037fb81c0cd282b81c0ca285381c0c7288381c0c528ab81c0c328d381c0c128f381c0bf291b81c0bd294381c0bb296b81c0b9299b81c0b729bb81c0b529e381c0b32a0b81c0b12a3381c0af2a5b81c0ad2a7b81c0aa2aa381c0a82ac381c0a62aeb81c0a42b0b81c0a12b2b81c09f2b4381c09d2b6381c09c2b7b81c09b2b9381c09a2bab81c09a2bc381c09a2bdb81c09a2bf381c09a2c0381c09b2c1b81c09c2c2b81c09d2c3b81c09e2c4b81c0a02c5b81c0a12c6b81c0a32c7b81c0a62c8381c0a82c9381c0ab2c9b81c0ae2ca381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13414 :=
  Segment.checked (readColumns 128 0x216e0700aca0ce0700a8a02e0702150a2937e381c084420a0deae0702c96484420a11dae070355aac964ac964844209d9ac2717009c5d0e07009c9dee07009c9e8e07009c9f2e0700a09fae0700a4a02e0700a4a08e0700a8a0ee0700aca14e0700b4a18e0700b8a1ce0700bca20e0700c4a24e0700c8a26e0700d0a28e0700d8a2ae0700e0a2ae0700e8a2ae0700f4a2ce0700fca2ae070108a2ae070110a2ae07011ca28e070128a26e070134a24e070140a22e07014ca1ee07015ca1ce07016ca1ae07017ca16e07018ca14e07019ca12e0701aca10e0701c0a0ce0701d0a0ae0701e4a08e0701f8a06e07020ca06e070220a04e070234a02e070248a00e07025c9fee0702749fce0702889fae07029c9f8e0702b49f4e0702cc9f0e0702e49e8e0703049dee0703289c6e07036480000000000000000000176a216326859a9516a2485b49016fa385c4e0702349cae0702349cee0702349d2e0702349d6e0702349dae0702389dee07023c9e0e0702409e2e0702449e4e07024c9e6e0702549e8e07025c9eae0702649eae0702709eae07027c9e8e0702889e6e0702989e4e0702a49e2e0702b89dee0702c89d8e0702dc9d4e0702f49cee07030c9c8e07032c9c0d7187be4620f118839c622e1189381c0dd289381c0da289b81c0d6289b81c0d3289b81c0d0289b81c0cd289b81c0cb289b81c0c8289b81c0c5289381c0c3289381c0c0289381c0be288b81c0bc288381c0ba288381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨72,80,192,208,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13265 :=
  Segment.checked (readColumns 128 0x230e0702c0a2ee0702b8a2ae0702b0a28e0702a8a26e0702a4a24e07029ca20e070298a1ce070294a18e070290a14e07028ca10e070288a0ce070288a06e070284a02e0702849fce0702849f8e0702849f2e0702849ece0702849e8e0702889e2e0702889dce07028c9d6e0702909d0e0702949cae0702989c4e07029c9bea916daac5acae167ac8400001e2e0703709f6e070364a04e07035ca12e070358a1ce070350a28e07034ca32e070348a3ae070348a42e070344a4ae070344a52e070344a58e070344a5ee070344a64e070348a6ae070348a6ee07034ca74e07034ca78e070350a7ce070354a80e070358a82e07035ca86e070360a88e070364a8ae070368a8ce07036ca8ce070370a8ce070378a8ae01a2b84688e61a13ac680f019f3d94e9c29d3f55c9429ac196690296c4d6c8d25c2285728815d2185748415d20c5728115c20056e7f15b1f45687c1591ec55e7b1561e8552791521e45dae070365387b37b381c0d44a1f4df8e0703451085381381c0cf283b81c0cd286381c0cb288381c0c928ab81c0c728d381c0c428f381c0c2291b81c0c0294381c0bd296b81c0bb298b81c0b829b381c0b629db81c0b32a0381c0b02a2381c0ad2a4b81c0aa2a6b81c0a72a9381c0a42ab381c0a12ad381c09f2af381c09c2b1381c09a2b3381c0982b4b81c0972b6381c0972b7b81c0972b9381c0972bab81c0972bbb81c0982bd381c0992be381c09a2bf381c09b2c0b81c09d2c1b81c09f2c2b81c0a02c3381c0a32c4381c0a52c5381c0a82c5b81c0ab2c6381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13327 :=
  Segment.checked (readColumns 128 0x21ce0700cca14e0700c4a0ce0700c4a00e070221103037db81c088440bcde8e0702d16888440bd1d6e070365ae2e36b8b85c4e0700b89d2e0700b89e0e0700bc9eae0700bc9f2e0700c09fae0700c0a02e0700c4a08e0700c8a0ee0700cca12e0700d4a16e0700d8a1ae0700dca1ee0700e4a20e0700eca24e0700f4a24e0700fca26e070104a26e07010ca26e070114a26e070120a26e070128a24e070134a22e070140a20e070148a1ee070154a1ce070164a18e070170a14e070180a12e070190a0ee0701a0a0ae0701b0a08e0701c4a04e0701d4a02e0701e8a00e0701fc9fee07020c9fce0702249fae0702389f8e07024c9f6e0702609f4e0702749f2e0702889f0e07029c9f0e0702b09eee0702c49ece0702d89e8e0702ec9e6e0703049e0e0703209d6e07033c80000000000000000000182a4165a705a69816ca545be92171381c091272b81c08f274381c08f275381c08f276381c08f277b81c08f278b81c08f279381c09027a381c09127b381c09327bb81c09427c381c09627cb81c09827d381c09a27d381c09c27db81c09f27d381c0a227d381c0a527cb81c0a827bb81c0ac27ab81c0b0279381c0b5277381c0ba275b81c0c0273b81c0c6288c1dc8e07033ce2efc70370a32f218d3a0634e018db81c0db28db81c0d728db81c0d328db81c0d028e381c0cd28e381c0c928e381c0c628e381c0c328db81c0c128db81c0be28db81c0bb28d381c0b928d381c0b628cb81c0b428c381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨72,80,208,224,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13923 :=
  Segment.checked (readColumns 128 0x8cb81c0af28c381c0ad28c381c0ab28bb81c0a928b381c0a728a381c0a5289b81c0a3289381c0a2288381c0a0287b81c09f286b81c09e285381c09d284381c09c283381c09c282381c09b280b81c09b27f381c09b27e381c09a27cb81c09a27b381c09a27a381c09b278b81c09b277381c09b275b81c09c274381c09c272b81c09d271381c09e26fa7c5b4a016aa8459ca3162a9057aa71079b81c0db27e381c0d8282381c0d6285b81c0d4288b81c0d228b381c0d128db81c0cf28fb81c0ce292381c0ce294381c0cd295b81c0cd297b81c0cc299381c0cc29ab81c0cc29c381c0cd29d381c0cd29eb81c0ce29fb81c0ce2a0b81c0cf2a1b81c0d02a2b81c0d12a3b81c0d22a4381c0d42a4b81c0d52a5381c0d62a5b81c0d82a5b81c0d92a5b81c0db2a5b81c0dc2a5381c0de2a4b80690e41a3ba468aee1a1bcc680f919e3fc66f0719844854e95155a4055a8d15722855e88157a1855c8415720c55a81155a005547e1531f85dce07035d3e7f37bb81c0d24c200dfae07033d2083381b81c0cd284381c0cb286b81c0c9288b81c0c728b381c0c528db81c0c3290381c0c1292381c0be294b81c0bc297381c0ba299b81c0b729c381c0b529e381c0b22a0b81c0af2a3381c0ac2a5381c0a92a7b81c0a62a9b81c0a32abb81c0a02adb81c09c2afb81c0992b1b81c0972b3381c0952b4b81c0952b6381c0952b7b81c0952b9381c0952ba381c0962bbb81c0972bcb81c0982be381c0992bf381c09a2c0381c09c2c1381c09e2c2381c0a02c3381c0a22c4381c0a52c4b81c0a82c5b81c0ab2c6381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13438 :=
  Segment.checked (readColumns 128 0x21ce0700cca14e0700c8a0ce0700c4a00e070221103037db81c088440bcde8e0702d16888440bd1d6e07036db6d56ab2994b45a21d0e2e76b8b85c4e0700b89d4e0700b89e0e0700b89ece0700bc9f4e0700bc9fee0700c0a04e0700c4a0ce0700c8a12e0700cca18e0700d0a1ee0700d4a22e0700d8a26e0700e0a2ae0700e8a2ee0700eca30e0700f4a32e0700fca34e070104a36e07010ca36e070118a36e070120a36e07012ca34e070134a34e070140a32e07014ca30e070158a2ce070168a26e070174a22e070184a1ee070190a1ae0701a0a16e0701b0a12e0701c4a0ee0701d4a0ae0701e4a08e0701f8a04e07020ca02e0702209fee0702309fce0702449fae0702589f6e07026c9f4e0702849f2e0702989f0e0702ac9eee0702c49eae0702dc9e6e0702f49e0e0703109d6e0703348000000000000000000000188a31672745aa9916da585c095171b81c093272b81c093274381c093275381c093276381c093277381c093278381c094278b81c095279b81c09627a381c09827ab81c09a27b381c09c27bb81c09e27bb81c0a027bb81c0a327bb81c0a627b381c0aa27a381c0ad279b81c0b1278381c0b6276b81c0ba275381c0c0273b81c0c6288c11c8e070338e2cfa70370a32f118cb9c634e018d381c0db28db81c0d728db81c0d328e381c0d028e381c0cd28e381c0c928e381c0c628e381c0c328e381c0c028e381c0be28e381c0bb28e381c0b828db81c0b628db81c0b328d381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨72,80,208,224,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13782 :=
  Segment.checked (readColumns 128 0x8b381c0b128ab81c0af28a381c0ad289b81c0ab289381c0a9288b81c0a8288381c0a6287b81c0a4286b81c0a3285b81c0a2284b81c0a1283b81c0a0282b81c09f281b81c09f280381c09e27f381c09e27db81c09e27cb81c09e27b381c09e279b81c09e278381c09e277381c09e275b81c09f274381c09f272b81c0a0271381c0a126fa885b6a316b2945a0a61642a457cac10079b81c0db27eb81c0d8282b81c0d6286381c0d4289381c0d228bb81c0d128e381c0d0290381c0cf292b81c0ce294b81c0ce296b81c0cd298381c0cd299b81c0cd29b381c0cd29cb81c0ce29e381c0ce29fb81c0cf2a0b81c0cf2a1b81c0d02a2b81c0d12a3b81c0d22a4381c0d32a5381c0d42a5b81c0d52a6381c0d72a6381c0d82a6b81c0da2a6b81c0db2a6381c0dd2a6381c0de2a5b80694e51a4ba468eee1a2bcc684f919fc0067507199c494a95254a405568d156a2855a88156a1855a84156a0c558811552005527f1539f85467d177b81c0d74e1f8deee0703452a8137f381c0ce282381c0cc284b81c0c9287381c0c7289381c0c528bb81c0c328e381c0c1290b81c0bf293381c0bd295381c0bb297b81c0b929a381c0b629cb81c0b429f381c0b22a1381c0af2a3b81c0ad2a6381c0aa2a8381c0a72aab81c0a42acb81c0a12aeb81c09f2b0b81c09c2b2381c0992b4381c0982b5b81c0972b7381c0972b8b81c0972ba381c0972bbb81c0972bcb81c0982be381c0992bf381c09a2c0381c09b2c1381c09d2c2381c09e2c3381c0a02c4381c0a32c5381c0a52c5b81c0a82c6b81c0ab2c7381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13403 :=
  Segment.checked (readColumns 128 0x87381c031285381c030283381c02f280381c087438b8df6e07021d0e2d37a381c0b359a190c2c475b81c0d96b8b0dae2c171381c02c275381c02c278381c02c27ab81c02c27d381c02d27f381c02d281381c02e282b81c02f284b81c030285b81c031287381c033288381c034289381c03628a381c03728b381c03928bb81c03b28c381c03d28c381c03f28cb81c04128cb81c04428cb81c04628cb81c04928c381c04b28c381c04e28bb81c05128b381c05428a381c057289381c05b288381c05f287381c063286381c066285381c06b284b81c06f283b81c073282b81c078282381c07c281b81c081280b81c086280381c08b27fb81c09027f381c09527eb81c09a27e381c09f27db81c0a527cb81c0aa27c381c0b027b381c0b627a381c0bc278b81c0c3276381c0cd200000000000000000000006128c5989c169a645b29616f2505c4e07024c9c8e0702489cee0702489d2e0702489d6e0702489dae0702489dee07024c9e0e0702509e4e0702589e6e07025c9e8e0702649eae07026c9eae0702749ece0702809ece0702889eae0702949eae0702a49e6e0702b49e4e0702c49dee0702d49dae0702e89d4e0703009cee0703189c8e070338a26fc70370a2af218b3a462ee018bb81c0dc28c381c0d928c381c0d528c381c0d228cb81c0ce28cb81c0cb28cb81c0c828cb81c0c528cb81c0c228cb81c0c028cb81c0bd28c381c0ba28c381c0b828bb81c0b628bb81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨72,80,192,208,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13034 :=
  Segment.checked (readColumns 128 0x222e0702d4a20e0702cca1ce0702c4a1ae0702c0a18e0702b8a16e0702b4a12e0702b0a0ee0702aca0ae0702a8a06e0702a4a02e0702a49fce0702a49f8e0702a09f2e0702a09eee0702a09e8e0702a49e2e0702a49dee0702a89d8e0702a89d2e0702ac9cce0702b09c6e0702b49c0af16e2c45b0b4169adc594be1000000079381c0db27e381c0d8281b81c0d7285381c0d5288381c0d428b381c0d328d381c0d328fb81c0d2291b81c0d2293b81c0d2295b81c0d2297b81c0d2299381c0d229ab81c0d329c381c0d329db81c0d429eb81c0d429fb81c0d52a0b81c0d62a1b81c0d72a2b81c0d82a3381c0d92a4381c0da2a4b81c0db2a4b81c0dc2a5381c0dd2a5381c0de2a5380692e21a439c68eec5126ca8af155a4ca86f657a3ca80fd59a2ca77055aa24a6b0f5ba189708415ca085728115c20056e7e15b1f456a7c15a1ec5647a1581e855a791559e054e781521e053e78177381c0d84b9e8deee07034d187f37eb81c0d0281b81c0cd284381c0cb286b81c0c9289381c0c728bb81c0c428db81c0c2290381c0c0292b81c0be295381c0bc297b81c0b929a381c0b729c381c0b529eb81c0b32a1381c0b02a3b81c0ae2a6381c0ab2a8381c0a92aab81c0a72acb81c0a42af381c0a22b1381c0a02b3381c09d2b4b81c09c2b6b81c09b2b8381c09b2b9b81c09a2bb381c09a2bcb81c09a2bdb81c09b2bf381c09b2c0381c09c2c1b81c09d2c2b81c09e2c3b81c0a02c4b81c0a22c5b81c0a42c6381c0a62c7381c0a82c8381c0ab2c8b81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13288 :=
  Segment.checked (readColumns 128 0x21ce0700b8a14e0700b4a0ae0700b0a00e0702190c2b37db81c085428a8de8e0702cd6685428a91d6e070369aa2a36b8a45c4e0700a49d2e0700a89dee0700a89e8e0700a89f0e0700ac9f8e0700b0a00e0700b4a06e0700b4a0ce0700bca10e0700c0a14e0700c4a18e0700cca1ae0700d0a1ce0700d8a1ee0700e0a20e0700e8a20e0700f0a20e0700f8a20e070104a20e07010ca20e070118a1ee070120a1ce07012ca1ce070138a1ae070144a18e070154a14e070160a12e070170a10e070180a0ce070190a0ae0701a0a08e0701b4a06e0701c4a04e0701d8a02e0701eca00e0702009fee0702149fee07022c9fce0702409fae0702549fae0702689f8e07027c9f6e0702909f6e0702a89f4e0702bc9f2e0702d09eee0702e49eae0702fc9e4e0703189dae07033880000000000000000000172a616327059c9716aa505b69117023c5c6e0702389cce0702349d0e0702349d6e0702349dae0702349dee0702389e2e07023c9e4e0702409e8e0702449eae0702489ece0702509eee0702589f0e0702609f0e07026c9f0e0702749f0e0702809eee0702909ece07029c9e8e0702ac9e4e0702bc9e0e0702d09dae0702e49d4e0702fc9cee0703189c8e070338a1d0270370a24f6189bb4626e218a381c0de28a381c0da28ab81c0d628ab81c0d328ab81c0d028ab81c0cd28ab81c0ca28ab81c0c728ab81c0c528a381c0c228a381c0c028a381c0bd289b81c0bb289381c0b9288b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨72,80,208,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13643 :=
  Segment.checked (readColumns 128 0x89381c0b4289381c0b2288b81c0b0288381c0ae287b81c0ac287381c0aa286381c0a9285b81c0a7285381c0a6284381c0a5283381c0a4282381c0a3280b81c0a327fb81c0a227eb81c0a227d381c0a227c381c0a127ab81c0a1279381c0a1278381c0a2276b81c0a2275381c0a2273b81c0a3272381c0a4271381c0a526f2985b6a716b2a05a2aa1652b457cb3100079b81c0db27eb81c0d8282b81c0d6286381c0d4289381c0d228c381c0d128eb81c0d0291381c0cf293381c0cf295381c0ce297381c0ce298b81c0ce29ab81c0ce29c381c0ce29db81c0ce29f381c0cf2a0381c0cf2a1381c0d02a2b81c0d12a3b81c0d22a4381c0d32a5381c0d42a5b81c0d52a6b81c0d62a7381c0d72a7381c0d82a7b81c0da2a7b81c0db2a7381c0dd2a738069ae11a6398696ea1a4bbc68ef41a2be86830019ec21469529bc454e90254a345568a1562205588615621055883155a04554801541fc54e7e1529f45427d177b81c0d64c9f8df0e070341228137fb81c0cd282381c0ca285381c0c8287b81c0c6289b81c0c428c381c0c228eb81c0c0291381c0be293b81c0bc296381c0ba298b81c0b829b381c0b629d381c0b329fb81c0b12a2381c0af2a4b81c0ad2a6b81c0aa2a9381c0a82ab381c0a52ad381c0a32afb81c0a02b1381c09e2b3381c09b2b5381c09a2b6b81c0992b8381c0992b9b81c0982bb381c0982bcb81c0992bdb81c0992bf381c09a2c0381c09b2c1381c09c2c2b81c09d2c3b81c09f2c4b81c0a12c5381c0a32c6381c0a52c7381c0a82c7b81c0ab2c8b81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13391 :=
  Segment.checked (readColumns 128 0x21ce0700b8a14e0700b4a0ce0700b0a02e0702190c2b37db81c086430acde8e0702cd6685428a91d8e070369ac2a36b8a45c4e0700a49d2e0700a49e0e0700a89eae0700a89f4e0700a89fce0700aca04e0700b0a0ae0700b4a10e0700b8a16e0700bca1ae0700c0a1ee0700c8a22e0700cca26e0700d4a28e0700dca2ce0700e4a2ce0700eca2ee0700f4a2ee0700fca30e070104a2ee070110a2ee070118a2ee070124a2ce070130a2ae07013ca28e070148a24e070154a22e070164a1ee070174a1ae070184a18e070194a14e0701a4a12e0701b4a0ee0701c4a0ce0701d8a08e0701eca06e0701fca04e070210a02e070224a00e0702389fee0702509fce0702649fae0702789f8e07028c9f6e0702a49f4e0702bc9f0e0702d49ece0702ec9e4e07030c9dae0703308000000000000000000000180a31652705a29816ba545ba931702485c8e0702449cce0702449d0e0702449d4e0702449d8e0702489dce0702489dee07024c9e2e0702549e4e0702589e6e0702609e8e0702689e8e0702709eae07027c9eae0702889e8e0702949e6e0702a09e4e0702b09e2e0702c09dee0702d09d8e0702e49d2e0702fc9cee0703189c8e070338a1cff70370a24f4189bb0626e218a381c0de28a381c0da28ab81c0d728ab81c0d328ab81c0d028b381c0cd28b381c0ca28b381c0c728b381c0c428ab81c0c228ab81c0bf28ab81c0bd28a381c0ba28a381c0b8289b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨72,80,208,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13515 :=
  Segment.checked (readColumns 128 0x87b81c0b6287381c0b4286b81c0b3286381c0b1285b81c0af285381c0ad284b81c0ac283b81c0aa283381c0a9282381c0a8281381c0a7280381c0a727f381c0a627db81c0a627cb81c0a527b381c0a527a381c0a5278b81c0a5277b81c0a5276381c0a6274b81c0a6273381c0a7271b81c0a82702a05baaa16d2ac5aaad1682bc592b31000007a381c0da27f381c0d7283381c0d5286b81c0d4289b81c0d228cb81c0d128f381c0d0291b81c0d0293b81c0cf295b81c0cf297b81c0ce299b81c0ce29b381c0ce29cb81c0cf29e381c0cf29fb81c0cf2a1381c0d02a2381c0d12a3381c0d12a4381c0d22a5381c0d32a6381c0d42a6b81c0d52a7381c0d62a7b81c0d72a8381c0d92a8381c0da2a8381c0dc2a8381c0dd2a838069ee21a739869aeb1a5bc0692f51a3be86890051250a81085323ca751154230a5d1f5522495687155a1455683155a0855481154a005507f1531f85487d1511f053c7c178381c0d54b9f8df2e070341188337fb81c0cc282b81c0c9285b81c0c7288381c0c528a381c0c328cb81c0c128f381c0bf291b81c0bd294381c0bb296b81c0b9299381c0b729bb81c0b529e381c0b32a0381c0b12a2b81c0af2a5381c0ac2a7b81c0aa2a9b81c0a82ac381c0a62ae381c0a32b0381c0a12b2381c09f2b4381c09d2b6381c09c2b7b81c09b2b9381c09a2bab81c09a2bc381c09a2bdb81c09a2beb81c09a2c0381c09b2c1381c09c2c2b81c09d2c3b81c09e2c4b81c0a02c5b81c0a22c6b81c0a42c7381c0a62c8381c0a82c8b81c0ab2c9b81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13364 :=
  Segment.checked (readColumns 128 0x87381c02c285381c02b283381c085428a8e02e0702150a2937db81c084420a0de8e0702c96484420a11d8e070369aa2736b89c5c4e07009c9d2e07009c9dee07009c9eae0700a09f2e0700a09fae0700a4a02e0700a4a08e0700a8a0ee0700aca14e0700b4a1ae0700b8a1ee0700bca20e0700c4a24e0700cca26e0700d0a28e0700d8a2ae0700e0a2ce0700e8a2ce0700f4a2ce0700fca2ce070108a2ae070110a2ae07011ca28e070128a28e070134a26e070140a22e07014ca20e07015ca1ce07016ca1ae07017ca16e07018ca14e07019ca12e0701aca0ee0701c0a0ce0701d0a0ae0701e4a08e0701f8a06e07020ca04e070220a02e070234a00e0702489fee07025c9fee0702749fce0702889f8e0702a09f6e0702b89f2e0702d09eee0702e89e6e0703089dce070330800000000000000000000017aa316427059e9716b2505b6921702445c6e0702409cae0702409d0e0702409d4e0702409d6e0702449dae0702449dee07024c9e0e0702509e2e0702549e4e07025c9e6e0702649e8e07026c9e8e0702789e8e0702849e6e0702909e4e07029c9e2e0702ac9e0e0702bc9dce0702d09d8e0702e49d2e0702fc9cce0703149c8e0703389c0dc1873dc61eef187b94620e0188b81c0dc288b81c0d8289381c0d5289381c0d2289381c0cf289381c0cc289381c0c9289381c0c7289381c0c4289381c0c2288b81c0bf288b81c0bd288381c0bb288381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨64,80,192,224,81920,98304⟩ := (cutA 72 (cutF 90112 (cutB 208 b0_ok (cutF 86016 b1_ok b2_ok)) (cutB 208 b3_ok (cutF 94208 b4_ok b5_ok))) (cutF 90112 (cutB 208 b6_ok (cutF 86016 b7_ok b8_ok)) (cutB 208 b9_ok (cutF 94208 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
