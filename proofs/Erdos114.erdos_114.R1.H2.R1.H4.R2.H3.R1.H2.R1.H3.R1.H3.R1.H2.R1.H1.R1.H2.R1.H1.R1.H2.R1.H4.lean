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
def b0 : Box := ⟨64,72,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13611 :=
  Segment.checked (readColumns 128 0x8d381c0ad28cb81c0ab28c381c0a928c381c0a728bb81c0a528ab81c0a328a381c0a1289b81c0a0288b81c09f288381c09d287381c09c286381c09b285381c09a284381c099282b81c099281b81c098280381c09827f381c09827db81c09827c381c09727ab81c097279b81c098278381c098276b81c098275381c098273b81c099271b81c09a2702685b89b16aa7059a9d162a78578a1178381c0dd27d381c0d9281381c0d7284b81c0d4287b81c0d228a381c0d028cb81c0ce28f381c0cd291381c0cb293381c0ca295381c0c9296b81c0c9298b81c0c929a381c0c829bb81c0c929cb81c0c929e381c0c929f381c0ca2a0381c0cb2a1381c0cc2a2381c0cd2a3381c0ce2a3b81c0cf2a4381c0d02a4b81c0d22a5381c0d32a5b81c0d52a5b81c0d72a5b81c0d92a5381c0db2a5381c0dc2a4b81c0de2a438468ce61a2bac684f01a03d8678fc19c4106630d10000000000075b81c0d927a381c0d327d381c0d027fb81c0ce282381c0cc284b81c0ca286b81c0c8289381c0c728b381c0c528db81c0c328fb81c0c1292381c0c0294b81c0bd296b81c0bb299381c0b929bb81c0b729e381c0b52a0381c0b22a2b81c0b02a5381c0ad2a7381c0aa2a9381c0a72abb81c0a42adb81c0a12af381c09f2b1381c09d2b2b81c09b2b4381c09b2b5b81c09a2b7381c09a2b8b81c09a2b9b81c09b2bb381c09b2bc381c09c2bdb81c09d2beb81c09f2bfb81c0a02c0b81c0a22c1b81c0a42c2381c0a62c3381c0a92c4381c0ac2c4b81c0af2c5381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13086 :=
  Segment.checked (readColumns 128 0x85381c035283381c034280b81c03327db81c089448c8deae0702d56a89448c51dae07032d96b55aa25123156b8c45c030174b81c030278381c03027b381c03127db81c03127fb81c032281b81c032283b81c033285381c034286b81c035288381c037289b81c03828ab81c03928bb81c03b28cb81c03d28db81c03e28e381c04028eb81c04228f381c04528fb81c04728fb81c049290381c04c28fb81c04e28fb81c05128f381c05428f381c05728db81c05a28cb81c05e28bb81c06128a381c065289381c069287b81c06d286b81c071285381c075284381c07a283381c07e282381c083281381c088280381c08c27f381c09127e381c09627db81c09b27cb81c0a027c381c0a627b381c0ab27ab81c0b1279b81c0b6278b81c0bd277b81c0c4275b81c0cc271381c0da200000000000000000000005f2ac594a21692745b29a16f2645c4e07025c9c8e07025c9cce0702589d0e0702589d4e0702589d8e07025c9dae0702609dee0702649e0e0702689e2e0702709e4e0702749e6e07027c9e6e0702889e6e0702909e6e07029c9e6e0702a89e4e0702b89e0e0702c89dee0702d89d8e0702e89d4e0703009cee0703189c8e070334a24fe70360a2cf318bbac630e118cb81c0dd28cb81c0d928d381c0d528db81c0d228db81c0ce28e381c0cb28e381c0c828e381c0c528e381c0c228e381c0bf28e381c0bc28e381c0ba28e381c0b728e381c0b428db81c0b228db81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨64,72,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13449 :=
  Segment.checked (readColumns 128 0x22ce0702c0a2ae0702b8a28e0702b0a26e0702a8a24e0702a0a22e07029ca20e070294a1ee07028ca1ae070288a18e070284a14e07027ca10e070278a0ce070278a08e070274a02e0702749fee0702709f8e0702709f4e0702709eee0702709eae0702709e4e0702709dee0702709d8e0702709d2e0702749cce0702749c6e0702789c09f16e2805aea116828858ea415fa94564ac178381c0dc27db81c0d9281b81c0d6285381c0d4288381c0d228ab81c0d028d381c0cf28fb81c0cd291b81c0cc294381c0cb295b81c0cb297b81c0ca299381c0ca29ab81c0ca29c381c0ca29db81c0ca29f381c0cb2a0381c0cb2a1381c0cc2a2381c0cd2a3381c0ce2a4381c0cf2a4b81c0d02a5b81c0d12a6381c0d32a6b81c0d42a6b81c0d62a6b81c0d82a6b81c0d92a6b81c0db2a6381c0dd2a5b80694e31a4b9c68eec1a2bc4684f719fbf46770419ac3864b201000000000076381c0d827ab81c0d227db81c0cf280381c0cc282b81c0ca285381c0c8287381c0c7289b81c0c528bb81c0c328e381c0c2290b81c0c0292b81c0be295381c0bc297b81c0ba29a381c0b829cb81c0b629eb81c0b42a1381c0b22a3b81c0b02a6381c0ae2a8381c0ab2aab81c0a92acb81c0a62aeb81c0a42b0b81c0a12b2381c09f2b4381c09e2b5b81c09d2b7381c09c2b8b81c09c2b9b81c09c2bb381c09c2bcb81c09d2bdb81c09d2beb81c09e2c0381c0a02c1381c0a12c2381c0a32c3381c0a52c3b81c0a72c4b81c0a92c5381c0ac2c6381c0af2c6b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13031 :=
  Segment.checked (readColumns 128 0x85381c032283381c031280b81c03027db81c088440bcdeae0702d16887438b91dae07032994b45a21d0e2e56b8b85c02d174b81c02d277b81c02d27ab81c02e27d381c02e27fb81c02f281b81c02f283381c030284b81c031286381c032287b81c034289381c03528a381c03628b381c03828c381c03a28cb81c03c28d381c03e28db81c04028e381c04228eb81c04428eb81c04628eb81c04928eb81c04c28e381c04e28e381c05128d381c05428cb81c05828b381c05b28a381c05f289381c063288381c066287381c06b286381c06f284b81c073284381c078283381c07c282381c081281381c086280381c08b27fb81c09027eb81c09527e381c09a27d381c09f27cb81c0a427c381c0aa27b381c0af27ab81c0b5279b81c0bb278381c0c3276381c0cb271381c0da200000000000000000000005e2a8590a11682705ae9916ea5c5c096171b81c095272b81c095273b81c095274b81c095275b81c096276381c096277381c098277b81c099278381c09a278b81c09c279381c09e279381c0a1279381c0a3279381c0a6278b81c0a9278b81c0ad277b81c0b1277381c0b5276381c0ba274b81c0bf273b81c0c5272381c0cd284419c0d8288bd8624ee189b90628e018ab81c0db28b381c0d728b381c0d428bb81c0d128bb81c0ce28c381c0ca28c381c0c728c381c0c528c381c0c228c381c0bf28c381c0bc28c381c0ba28bb81c0b728bb81c0b528bb81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨64,72,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13927 :=
  Segment.checked (readColumns 128 0x230e0702bca2ee0702b4a2ce0702aca2ce0702a4a2ae07029ca28e070294a26e07028ca24e070284a20e070280a1ee070278a1ae070274a18e07026ca14e070268a10e070264a0ce070260a08e070260a02e07025c9fee07025c9f8e0702589f4e0702589eee0702589e8e0702589e2e0702589dce0702589d6e0702589d0e0702589cae0702589c4e07025c9bc9716c26059e99163a6857e9b178381c0dd59a80df4e070364a06e070358a14e07034ca20e070344a2ae070338a34e070330a3ee070328a46e070320a4ee07031ca56e070318a5ee070314a64e070310a6ce070310a72e07030ca76e070310a7ce070310a82e070310a86e070314a8ae070318a8ee07031ca92e070320a94e070324a98e07032ca9ae070330a9ce070338a9ce070340a9ee070348a9ee070350a9ee070358a9ee070360a9ce070368a9ce070370a9ae070378a96e11a5398690eb1a33c0686f51a03f06790319b42c65b1710000000075b81c0d8279b81c0d227cb81c0ce27eb81c0cc281381c0ca283381c0c9285381c0c7287381c0c6289381c0c528bb81c0c328db81c0c2290381c0c0292381c0bf294b81c0bd297381c0bc299b81c0ba29c381c0b829eb81c0b62a1381c0b42a3381c0b22a5b81c0b02a8381c0ae2aa381c0ab2ac381c0a92ae381c0a62b0381c0a42b1b81c0a32b3381c0a12b4b81c0a02b6381c0a02b7b81c09f2b9381c09f2ba381c0a02bbb81c0a02bcb81c0a12bdb81c0a22beb81c0a32bfb81c0a42c0b81c0a62c1b81c0a82c2b81c0ab2c3381c0ad2c4381c0b02c4b81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12709 :=
  Segment.checked (readColumns 128 0x84b81c036282b81c035280381c03427db81c08a450ccdeae0702d56a89448c91dae07032d96b55aa25123256b8c45c031174b81c031278381c03127ab81c03127d381c03127fb81c032281b81c032283b81c033285b81c034287381c035288b81c03628a381c03728b381c03928cb81c03a28db81c03c28eb81c03e28f381c040290381c042290b81c044291381c046291b81c048291b81c04b292381c04d292381c050292381c053291b81c056290b81c05928fb81c05c28e381c06028d381c06328bb81c06728a381c06b288b81c06f287381c073286381c078284b81c07c283b81c081282381c086281381c08a280381c08f27f381c09427e381c09927d381c09e27c381c0a427b381c0a927a381c0af279381c0b5278381c0bb277381c0c3275381c0cc271381c0da2000000000000000000000000063aa05a0a316ba805b89e1702745c6e0702709c8e0702709cce0702709d0e0702709d2e0702749d4e0702789d8e07027c9d8e0702849dae0702889dce0702909dce07029c9dce0702a49dce0702b09dce0702c09dae0702cc9d8e0702dc9d4e0702f09d0e0703049cce07031c9c8e0703389c0d81873d861eee188b90624e0189b81c0db28a381c0d828ab81c0d428b381c0d128bb81c0ce28bb81c0cb28c381c0c828c381c0c528c381c0c228cb81c0bf28cb81c0bc28cb81c0b928cb81c0b728c381c0b428c381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨64,72,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13770 :=
  Segment.checked (readColumns 128 0x89b81c0b2289b81c0b0289381c0ae288b81c0ac288381c0aa288381c0a8287b81c0a6286b81c0a5286381c0a3285b81c0a2284b81c0a0284381c09f283381c09e282381c09d281381c09c280381c09b27eb81c09b27db81c09a27cb81c09a27b381c09a279b81c09a278b81c09a277381c09a275b81c09a274381c09a272b81c09b271381c09b26f2705b49c169a745969e16127c574a2178381c0dc27db81c0d9281b81c0d6285381c0d3288b81c0d128b381c0cf28db81c0cd290381c0cb292b81c0ca294b81c0c8296b81c0c7298381c0c629a381c0c629bb81c0c529d381c0c529eb81c0c52a0381c0c62a1381c0c62a2b81c0c72a3b81c0c72a4b81c0c82a5b81c0c92a6381c0cb2a7381c0cc2a7b81c0cd2a8381c0cf2a8b81c0d12a8b81c0d32a8b81c0d52a8b81c0d72a8b81c0d92a8b81c0db2a8381c0dd2a7b8069ce31a639c694ec1a43c468cf71a13f467d0419cc346611810000000076381c0d727a381c0d127d381c0cd27fb81c0cb281b81c0c9283b81c0c7286381c0c5288381c0c428a381c0c328c381c0c128eb81c0c0290b81c0be293381c0bd295b81c0bc297b81c0ba29a381c0b929cb81c0b729f381c0b52a2381c0b42a4381c0b22a6b81c0b02a9381c0ae2ab381c0ac2ad381c0aa2af381c0a72b1381c0a62b3381c0a42b4b81c0a32b6381c0a22b7b81c0a22b9381c0a12ba381c0a12bbb81c0a12bcb81c0a12be381c0a22bf381c0a32c0381c0a42c1381c0a52c2381c0a72c3381c0a92c4381c0ab2c4b81c0ad2c5b81c0b02c6381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12672 :=
  Segment.checked (readColumns 128 0x212e0700cca0ae0700c8a00e070225123137db81c088440c0deae0702d16888440bd1dae07032994b45a221102f56b8b85c02e174b81c02e277b81c02e27ab81c02e27d381c02e27f381c02f281b81c02f283b81c030285381c031286b81c032288381c033289b81c03428b381c03628c381c03728d381c03928db81c03b28eb81c03d28f381c03f28fb81c041290381c043290b81c045290b81c048290b81c04b290b81c04d290381c050290381c05328f381c05628e381c05a28cb81c05d28bb81c06128a381c065289381c069288381c06d286b81c071285b81c076284b81c07a283381c07f282381c084281381c088280381c08d27f381c09327eb81c09827db81c09d27cb81c0a227bb81c0a827b381c0ae27a381c0b4279381c0ba277b81c0c2275b81c0cb271381c0da2000000000000000000000000062a9c59ca216aa7c5b69d17026c5c4e07026c9c8e0702689cce0702689cee07026c9d2e07026c9d4e0702709d6e0702789d8e07027c9d8e0702849dae07028c9dae0702989dae0702a09dae0702ac9dae0702bc9d8e0702c89d6e0702d89d4e0702ec9d0e0703009cce0703189c8e0703349c0d8183bf0614f3185ba061ae1187381c0dd287b81c0da288381c0d7288b81c0d3289381c0d0289b81c0cd289b81c0ca28a381c0c728a381c0c428a381c0c228a381c0bf28a381c0bc28a381c0ba28a381c0b728a381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨72,80,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13693 :=
  Segment.checked (readColumns 128 0x234e0702bca32e0702b0a30e0702a8a2ee0702a0a2ce070298a2ae070290a28e070288a26e070284a24e07027ca20e070278a1ee070270a1ae07026ca16e070268a12e070264a0ee070260a0ae070260a04e07025ca00e07025c9fae07025c9f4e0702589f0e0702589eae0702589e4e0702589dee0702589d8e07025c9d2e07025c9cce0702609c6e0702609be9916d2685a89b165a705869d15d2805e4e0703709f8e070364a08e070358a16e07034ca20e070344a2ce07033ca36e070334a3ee070330a48e070328a50e070324a56e070320a5ee070320a64e07031ca6ae07031ca70e07031ca76e070320a7ce070320a80e070324a84e070324a88e070328a8ce07032ca90e070330a92e070338a96e07033ca98e070340a9ae070348a9ae070350a9ae070358a9ae07035ca9ae070364a9ae07036ca98e070374a96e01a538c690e71a33b0688f21a0be067afe19cc18665101000000000076b81c0d727ab81c0d227d381c0cf27fb81c0cd282381c0cb284381c0c9286b81c0c8288b81c0c628ab81c0c528d381c0c328f381c0c1291b81c0bf294381c0bd296381c0bb298b81c0b929b381c0b729db81c0b52a0381c0b22a2381c0b02a4b81c0ad2a7381c0aa2a9381c0a82ab381c0a52ad381c0a22af381c09f2b1381c09d2b2b81c09c2b4381c09b2b5b81c09b2b7381c09a2b8381c09b2b9b81c09b2bab81c09b2bc381c09c2bd381c09d2be381c09f2bf381c0a02c0381c0a22c1381c0a42c2381c0a72c3381c0a92c3b81c0ac2c4b81c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13016 :=
  Segment.checked (readColumns 128 0x86b81c036284b81c035282b81c034280381c08a450ccdf4e070225123237a381c0b55aa251232475b81c0db6db59accb65ad56a89448c5db031171381c031275381c031278381c03127b381c03127db81c03127fb81c032281b81c033283b81c033285381c034286b81c035288381c037289b81c03828ab81c03928bb81c03b28cb81c03d28db81c03f28e381c04028f381c04328fb81c04528fb81c047290381c049290381c04c290381c04e290381c05128fb81c05428f381c05728e381c05a28d381c05e28bb81c06128ab81c065289381c069287b81c06d286b81c071285381c075284381c07a283381c07e282381c083281381c088280381c08c27f381c09127e381c09627d381c09c27cb81c0a127bb81c0a627b381c0ab27a381c0b1279381c0b7278381c0bd277381c0c5275381c0ce200000000000000000000000060ab0598a416a2805b49d17026c5c4e0702689c8e0702649cee0702649d0e0702649d4e0702689d8e0702689dae07026c9dee0702709e0e0702789e2e0702809e4e0702849e4e0702909e4e0702989e4e0702a49e4e0702b09e2e0702c09dee0702cc9dce0702dc9d8e0702f09d2e0703049cce0703209c6e07033ca22fc70370a2af118aba062ce018bb81c0dc28c381c0d828cb81c0d428cb81c0d128d381c0ce28d381c0ca28db81c0c728db81c0c428db81c0c128db81c0be28db81c0bb28db81c0b928db81c0b628db81c0b428d381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨72,80,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13519 :=
  Segment.checked (readColumns 128 0x22ae0702c8a2ae0702bca28e0702b4a26e0702aca24e0702a4a22e07029ca20e070298a1ee070290a1ce070288a18e070284a16e070280a12e07027ca0ee070274a0ae070274a06e070270a02e07026c9fce07026c9f8e07026c9f2e0702689eee0702689e8e0702689e2e0702689dce07026c9d6e07026c9d2e07026c9cce0702709c6e0702709be9d16da785ac9f16728058ca215f29041e6e07036c9fae070360a0ae070358a16e07034ca24e070344a2ee070340a38e070338a42e070334a4ae07032ca52e070328a5ae070328a62e070324a68e070324a6ee070324a74e070324a7ae070324a80e070324a84e070328a88e07032ca8ce07032ca90e070330a94e070338a96e07033ca9ae070340a9ce070344a9ee07034ca9ee070354a9ee070358aa0e070360a9ee070368a9ee070370a9ce070378a9ae01a6390696e91a4bb868cf31a23e4680ff19e41c66b101000000000077381c0d627b381c0d127db81c0ce280381c0cc282b81c0ca285381c0c8287381c0c6289381c0c528bb81c0c328db81c0c1290381c0c0292381c0be294b81c0bc297381c0ba299b81c0b829c381c0b629eb81c0b42a1381c0b22a3381c0b02a5b81c0ae2a8381c0ab2aa381c0a92ac381c0a62ae381c0a42b0381c0a12b2381c0a02b3b81c09e2b5381c09d2b6b81c09d2b8381c09c2b9b81c09c2bb381c09d2bc381c09d2bdb81c09e2beb81c09f2bfb81c0a02c0b81c0a12c1b81c0a32c2b81c0a52c3b81c0a72c4b81c0a92c5381c0ac2c5b81c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12980 :=
  Segment.checked (readColumns 128 0x21ae0700cca12e0700c8a0ae0700c4a00e070221103037d381c088440bcde8e0702d16888440bd1d6e070365ae2e36b8b85c4e0700b89d4e0700b89e0e0700b89eae0700b89f4e0700b89fee0700bca06e0700c0a0ce0700c0a14e0700c4a1ae0700cca20e0700d0a24e0700d4a28e0700dca2ce0700e0a30e0700e8a34e0700f0a36e0700f8a38e070100a3ae070108a3ae070110a3ae07011ca3ae070124a3ae070130a3ae07013ca38e070144a36e070150a32e070160a2ee07016ca2ae07017ca24e07018ca20e07019ca1ce0701aca18e0701bca14e0701cca10e0701e0a0ce0701f0a08e070204a04e070218a00e07022c9fee0702409fae0702549f8e0702689f4e07027c9f2e0702949eee0702a89ece0702c09e8e0702d89e4e0702f09dee0703109d4e07033480000000000000000000000017cab16528c5a49e16c2705bc9a1702645c8e0702609cce0702609d0e0702609d2e0702609d6e0702649d8e0702689dce07026c9dee0702749e0e0702789e0e0702809e2e07028c9e2e0702949e2e0702a09e0e0702ac9e0e0702bc9dce0702cc9dae0702dc9d6e0702ec9d2e0703049cce07031c9c6e07033ca150070370a20f4188bac624e2189b81c0dd28a381c0da28a381c0d628ab81c0d328b381c0d028b381c0cd28b381c0c928bb81c0c628bb81c0c428bb81c0c128bb81c0be28bb81c0bb28bb81c0b928b381c0b628b381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨72,80,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13988 :=
  Segment.checked (readColumns 128 0x22ee0702c4a2ce0702bca2ce0702b0a2ae0702a8a28e0702a0a26e070298a26e070290a24e070288a20e070280a1ee07027ca1ce070274a18e070270a14e07026ca12e070268a0ee070264a0ae070260a06e07025ca00e0702589fce0702549f6e0702549f2e0702549ece0702549e6e0702509e0e0702509dae0702549d4e0702549cee0702549c8e0702549c09616e2585ac97166a5c58a9815ea685e4e070371629f37eb81c0d8282381c0d5285b81c0d3288b81c0d028bb81c0cd28e381c0cb290b81c0c9292b81c0c7294b81c0c6296b81c0c4298b81c0c329a381c0c329bb81c0c229d381c0c229eb81c0c22a0381c0c32a1381c0c32a2b81c0c42a3b81c0c52a4b81c0c62a5b81c0c72a6381c0c82a7381c0c92a7b81c0cb2a8381c0cd2a8b81c0ce2a8b81c0d02a8b81c0d22a8b81c0d42a8b81c0d62a8b81c0d82a8381c0db2a7b81c0dd2a738069ae31a5ba0692ec1a3bc8688f81a0bf867b0519bc386591b1000000076b81c0d627a381c0d127cb81c0cd27f381c0cb281381c0c9283381c0c8285381c0c7287381c0c5289381c0c428b381c0c328d381c0c128f381c0c0291b81c0bf294381c0bd296381c0bb298b81c0ba29b381c0b829e381c0b62a0b81c0b42a3381c0b22a5381c0b02a7b81c0ae2a9b81c0ab2abb81c0a92adb81c0a62afb81c0a52b1381c0a32b3381c0a22b4b81c0a12b6381c0a02b7381c0a02b8b81c0a02ba381c0a02bb381c0a02bc381c0a12bdb81c0a22beb81c0a32bfb81c0a52c0b81c0a72c1b81c0a92c2381c0ab2c3381c0ae2c3b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12667 :=
  Segment.checked (readColumns 128 0x218e0700dca10e0700d8a08e0700d49fee070229143437d381c08a450ccde6e0702d56a8a450cd1d6e07036db6d96cb59accb65ad56a89448ca1ae32171381c031275381c031278381c03127ab81c03127d381c03227fb81c032281b81c033283b81c033285b81c034287381c035288b81c03628a381c03828bb81c03928cb81c03a28db81c03c28eb81c03e28fb81c040290381c042290b81c044291381c046291b81c048292381c04b292381c04d292381c050292381c053291b81c056291381c05928fb81c05c28eb81c06028d381c06428bb81c06728a381c06b288b81c06f287b81c074286381c078284b81c07c283b81c081282381c086281381c08b280381c08f27f381c09427db81c09a27d381c09f27c381c0a427b381c0aa27a381c0b0279381c0b6278381c0bc276b81c0c4274b81c0cd2094c8064f1f19247840000000000000000000000190ab168a985b0a316f2845c0a0171b81c09f272b81c09f273381c09f274381c0a0274b81c0a0275381c0a1275b81c0a3276381c0a4276b81c0a6276b81c0a9276b81c0ab276b81c0ae276b81c0b1276381c0b5275b81c0b9274b81c0bd274381c0c2272b81c0c8271b81c0d0270370618f41873b061ee2188381c0de289381c0da289b81c0d728a381c0d328a381c0d028ab81c0cd28b381c0ca28b381c0c728bb81c0c428bb81c0c128bb81c0be28bb81c0bb28bb81c0b928bb81c0b628bb81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨72,80,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13829 :=
  Segment.checked (readColumns 128 0x224e0702d0a24e0702c8a22e0702c0a22e0702b4a20e0702aca1ee0702a4a1ce07029ca1ae070294a18e070290a16e070288a12e070284a10e070280a0ce070278a0ae070274a06e070270a02e07026c9fee0702689fae0702689f4e0702649f0e0702649eae0702649e4e0702649e0e0702649dae0702649d4e0702649cee0702649c8e0702649c09a16ea685b09b168a705929d160a7856ea1179b81c0db27eb81c0d8282b81c0d5286381c0d3289381c0d028c381c0ce28eb81c0cc291381c0ca293381c0c9295381c0c7297381c0c6299381c0c529b381c0c529cb81c0c429e381c0c429fb81c0c42a1381c0c42a2381c0c52a3b81c0c52a4b81c0c62a5b81c0c72a6b81c0c82a7381c0c92a8381c0cb2a8b81c0cc2a9381c0ce2a9b81c0d02a9b81c0d12aa381c0d32aa381c0d52aa381c0d72a9b81c0d92a9b81c0db2a9381c0de2a8b8069ee51a73a4698ee1a53cc68ef91a1bfc67f0719cc3c6611c1000000076b81c0d527ab81c0d027d381c0cc27fb81c0ca281b81c0c8283b81c0c6285b81c0c5287b81c0c3289b81c0c228bb81c0c128db81c0bf290381c0be292b81c0bd294b81c0bb297381c0ba299b81c0b829c381c0b729eb81c0b52a1b81c0b42a4381c0b22a6381c0b02a8b81c0ae2ab381c0ac2ad381c0aa2af381c0a82b1381c0a62b2b81c0a52b4381c0a42b5b81c0a32b7381c0a22b8b81c0a22ba381c0a12bb381c0a12bcb81c0a22bdb81c0a22bf381c0a32c0381c0a42c1381c0a62c2381c0a72c2b81c0a92c3b81c0ab2c4b81c0ae2c5381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12614 :=
  Segment.checked (readColumns 128 0x86381c034284381c033282381c03227fb81c089448c4df4e0702211030379b81c0b45a2211030475b81c0da6b0bcdae2f171381c02e274b81c02e278381c02e27ab81c02e27d381c02f27f381c02f281b81c030283b81c030285381c031287381c032288b81c033289b81c03528b381c03628c381c03828d381c03928e381c03b28eb81c03d28f381c03f290381c041290381c043290b81c046290b81c048290b81c04b290b81c04d290b81c050290381c05328f381c05728e381c05a28d381c05e28bb81c06128ab81c065289381c069288381c06d286b81c071285b81c076284b81c07a283381c07f282381c084281381c089280381c08e27f381c09327e381c09827db81c09d27cb81c0a327bb81c0a827ab81c0ae279b81c0b5278b81c0bb277381c0c3275381c0cd200000000000000000000000000063aa45a0a416ba845b8a01702785c6e0702789c8e0702749cce0702789cee0702789d2e07027c9d4e0702809d6e0702889d6e07028c9d8e0702949d8e0702a09dae0702a89d8e0702b49d8e0702c09d6e0702d09d4e0702e09d2e0702f49cee0703089cae0703209c6e07033c9c0dc182be4610f0185398616e0186b81c0dc287381c0d9287b81c0d6288381c0d3288b81c0cf288b81c0cc289381c0c9289381c0c6289b81c0c4289b81c0c1289b81c0be289b81c0bb289b81c0b9289b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨64,72,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13282 :=
  Segment.checked (readColumns 128 0x88b81c0b4288b81c0b2288381c0b0287b81c0ae287381c0ac286b81c0aa286381c0a8285b81c0a7284b81c0a6284381c0a4283381c0a3282381c0a2281381c0a2280381c0a127eb81c0a127db81c0a027c381c0a027b381c0a0279b81c0a0278381c0a0277381c0a0275b81c0a1274381c0a1272b81c0a2271b81c0a227028c5b8a416ba985a2a7164aa457ead10078381c0dc27db81c0d9282381c0d6285b81c0d4288b81c0d228b381c0d128e381c0cf290381c0ce292b81c0cd294b81c0cc296b81c0cc298381c0cb29a381c0cb29bb81c0cb29d381c0cb29eb81c0cb2a0381c0cc2a1381c0cc2a2381c0cd2a3381c0ce2a4381c0cf2a5381c0d02a5b81c0d12a6b81c0d22a7381c0d32a7b81c0d52a7b81c0d72a7b81c0d82a7b81c0da2a7b81c0dc2a7b81c0de2a738069ae41a5ba0694ed1a43cc68af81a13f867d0519c4386591d1000000000076381c0d727ab81c0d127e381c0cd280b81c0cb283381c0c9285b81c0c7288381c0c528a381c0c328cb81c0c228eb81c0c0291381c0be293b81c0bc296381c0bb298b81c0b929ab81c0b729d381c0b529fb81c0b42a2381c0b22a4b81c0b02a7381c0ae2a9381c0ab2abb81c0a92adb81c0a72afb81c0a52b1b81c0a32b3b81c0a12b5381c0a02b6b81c09f2b8381c09e2b9b81c09e2bb381c09e2bcb81c09e2bdb81c09e2bf381c09f2c0381c0a02c1381c0a12c2381c0a22c3381c0a32c4381c0a52c5381c0a72c6381c0aa2c6b81c0ac2c7b81c0af2c8381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13007 :=
  Segment.checked (readColumns 128 0x214e0700bca0ce0700b8a02e07021d0e2d37db81c086430b0deae0702cd6686430b11dae070355aaca652cd6686430ad9ac2b1700a85d2e0700a89dee0700a89eae0700ac9f4e0700ac9fce0700b0a04e0700b0a0ce0700b4a12e0700b8a18e0700bca1ce0700c4a22e0700c8a26e0700cca2ae0700d4a2ce0700dca30e0700e4a32e0700eca34e0700f4a34e0700fca36e070104a36e070110a36e070118a34e070124a34e070130a32e07013ca30e070148a2ce070154a28e070164a24e070170a22e070180a1ee070190a1ae0701a0a16e0701b0a12e0701c4a0ee0701d4a0ce0701e8a08e0701fca06e070210a02e070224a00e0702389fee07024c9fae0702609f8e0702749f6e07028c9f2e0702a09f0e0702b89ece0702d09e8e0702e89e2e0703089dae07032c9c6e0703688000000000000000000000172aa16328059c9b16aa605b6961702545c4e0702509cae0702509cee0702509d0e0702509d4e0702509d8e0702549dae0702589dce0702609dee0702649e0e07026c9e2e0702749e2e0702809e2e0702889e2e0702949e0e0702a09dee0702b09dce0702c09dae0702d09d6e0702e49d2e0702f89cee0703149c8e0703309c0d8185be861af218739c61ee0188381c0dd288b81c0da289381c0d6289381c0d3289b81c0d0289b81c0cd289b81c0ca28a381c0c728a381c0c528a381c0c228a381c0bf289b81c0bd289b81c0ba289b81c0b8289381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨64,72,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13088 :=
  Segment.checked (readColumns 128 0x86b81c0b7286381c0b5285b81c0b3285381c0b2284b81c0b0284381c0ae283b81c0ac283381c0ab282381c0aa281b81c0a9280b81c0a727fb81c0a727eb81c0a627db81c0a627cb81c0a527b381c0a527a381c0a5278b81c0a5277b81c0a5276381c0a5274b81c0a6273b81c0a6272381c0a727029c5bca816d2a85acab1682b4592b11000078b81c0dc27e381c0d8282381c0d6285b81c0d4289381c0d228c381c0d128eb81c0d0291381c0cf293381c0ce295381c0cd297381c0cd299381c0cc29b381c0cc29cb81c0cc29e381c0cc29fb81c0cc2a0b81c0cd2a2381c0cd2a3381c0ce2a4381c0cf2a5381c0d02a6381c0d12a6b81c0d22a7b81c0d32a8381c0d42a8b81c0d62a8b81c0d72a8b81c0d92a9381c0da2a8b81c0dc2a8b81c0de2a838469ee51a73a8698ee1a53d0690f91a23fc6810619dc3c6631c1000000000076b81c0d727b381c0d027eb81c0cc281381c0c9284381c0c7286381c0c5288b81c0c328b381c0c128d381c0c028fb81c0be291b81c0bc294381c0bb296b81c0b9299381c0b729bb81c0b629e381c0b42a0b81c0b32a3381c0b12a5b81c0af2a8381c0ad2aa381c0ab2acb81c0aa2aeb81c0a82b0b81c0a62b2b81c0a42b4b81c0a22b6b81c0a12b8381c0a12b9b81c0a02bb381c0a02bcb81c09f2bdb81c09f2bf381c0a02c0381c0a02c1b81c0a12c2b81c0a22c3b81c0a32c4b81c0a42c5b81c0a62c6b81c0a82c7b81c0aa2c8381c0ad2c9381c0af2c9b81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12954 :=
  Segment.checked (readColumns 128 0x214e0700b0a0ae0700aca02e0702150a2a37db81c085428a4deae0702cd6685428a51dae070355aac964ac96484420a19ac2817009c5d0e07009c9dee0700a09e8e0700a09f2e0700a09fce0700a4a04e0700a4a0ae0700a8a10e0700aca16e0700b0a1ce0700b8a20e0700bca24e0700c4a28e0700c8a2ae0700d0a2ce0700d8a2ee0700e0a30e0700e8a30e0700f0a32e0700fca32e070104a30e070110a30e070118a30e070124a2ee070130a2ce07013ca28e07014ca26e070158a22e070168a1ee070178a1ce070188a18e070198a16e0701a8a12e0701bca10e0701cca0ce0701e0a0ae0701f4a08e070208a04e07021ca02e070230a00e0702449fee0702589fce0702709f8e0702849f6e07029c9f4e0702b49f0e0702cc9ece0702e49e4e0703049dce0703289c6e070368800000000000000000000016aab16227c59a9a169a5c5b29516f2505c4e07024c9c8e0702489cce0702489d0e07024c9d2e07024c9d6e0702509d8e0702549dae0702589dce0702609dee0702689e0e0702709e0e0702789e0e0702849e0e0702909dee07029c9dee0702ac9dce0702bc9d8e0702cc9d6e0702e09d2e0702f89cce0703109c8e0703309c0d810833e0610ec185390616e0186381c0dc286b81c0d9287381c0d6287381c0d3287381c0d0287b81c0cd287b81c0ca287b81c0c8287b81c0c5287b81c0c3287b81c0c0287381c0be287381c0bc286b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨64,72,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13595 :=
  Segment.checked (readColumns 128 0x21ee0702d8a1ce0702d0a1ae0702c8a1ae0702c0a18e0702b8a16e0702b0a14e0702a8a12e0702a0a10e07029ca0ce070298a0ae070290a06e07028ca04e070288a00e0702849fce0702809f8e07027c9f2e07027c9eee07027c9e8e0702789e4e0702789dee0702789dae0702789d4e0702789cee07027c9c8e07027c9c0a016f2805b4a116aa8859ca3162a94578a71078b81c0dc27e381c0d9282381c0d6285b81c0d4289381c0d128bb81c0cf28eb81c0ce290b81c0cc293381c0cb295381c0c9297381c0c9299381c0c829b381c0c729cb81c0c729e381c0c729fb81c0c72a1381c0c72a2381c0c82a3b81c0c82a4b81c0c92a5b81c0ca2a6b81c0cb2a7381c0cc2a8381c0cd2a8b81c0ce2a9381c0d02a9b81c0d22a9b81c0d42a9b81c0d52a9b81c0d72a9b81c0d92a9b81c0db2a9381c0de2a8b806a0e41a7ba469aee1a5bcc690f91a2bfc6830619dc386671910000000076381c0d627ab81c0d027db81c0cc280381c0c9282381c0c7284b81c0c5286b81c0c3288b81c0c228ab81c0c128d381c0bf28f381c0be291b81c0bd294381c0bb296381c0ba298b81c0b929b381c0b729db81c0b62a0381c0b42a2b81c0b32a5381c0b12a7b81c0af2aa381c0ae2ac381c0ac2aeb81c0aa2b0b81c0a82b2b81c0a72b4381c0a62b5b81c0a52b7381c0a42b8b81c0a32ba381c0a32bbb81c0a22bd381c0a22be381c0a32bf381c0a32c0b81c0a42c1b81c0a52c2b81c0a62c3b81c0a82c4b81c0a92c5b81c0ab2c6381c0ae2c7381c0b02c7b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 12606 :=
  Segment.checked (readColumns 128 0x212e0700c0a0ae0700bca00e07021d0e2e37db81c087438b4deae0702cd6686430b11dae070355aaca652cd6686430b19ac2b1700ac5d0e0700ac9dee0700ac9e8e0700ac9f2e0700ac9fce0700b0a04e0700b0a0ce0700b4a14e0700b8a1ae0700bca20e0700c0a24e0700c4a2ae0700cca2ee0700d0a30e0700d8a34e0700e0a36e0700e8a38e0700f0a3ae0700f8a3ce070100a3ce07010ca3ce070114a3ce070120a3ce07012ca3ae070138a3ae070144a36e070150a32e07015ca2ee07016ca2ae07017ca26e07018ca20e07019ca1ce0701aca18e0701bca14e0701d0a10e0701e0a0ce0701f4a0ae070208a06e07021ca02e0702309fee0702449fce0702589f8e07026c9f6e0702849f2e07029c9eee0702b09eae0702cc9e6e0702e49e0e0703049d8e0703289c4e0703688000000000000000000000000188a6166a805a89d16d26c5be9a171381c099271b81c099272b81c099273b81c099274381c09a274b81c09b275381c09c275b81c09e276381c0a0276381c0a2276b81c0a4276b81c0a7276b81c0aa276381c0ae275b81c0b1275381c0b6274b81c0ba274381c0bf273381c0c6272381c0cd2703604020aed183b94612e0185381c0dc286381c0d9286381c0d6286b81c0d3287381c0d0287381c0cd287b81c0ca287b81c0c8287b81c0c5287b81c0c2288381c0c0287b81c0bd287b81c0bb287b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨64,68,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13974 :=
  Segment.checked (readColumns 128 0x85b81c0b8285b81c0b6285381c0b4284b81c0b2284381c0b1283b81c0af283381c0ad282b81c0ac282381c0aa281381c0a9280b81c0a827fb81c0a627f381c0a527e381c0a427d381c0a427c381c0a327b381c0a227a381c0a2278b81c0a2277b81c0a1276b81c0a1275381c0a1274381c0a1272b81c0a1271b81c0a22702885baa216ca8c5aaa4168294592a6160aa05cce07037964af37b381c0d8280381c0d5284381c0d2287b81c0d028ab81c0ce28db81c0cc290381c0cb292b81c0c9294b81c0c8297381c0c7299381c0c729ab81c0c629cb81c0c629e381c0c529fb81c0c62a1381c0c62a2b81c0c62a3b81c0c72a4b81c0c72a6381c0c82a7381c0c92a7b81c0ca2a8b81c0cb2a9381c0cd2aa381c0ce2aa381c0d02aab81c0d22ab381c0d32ab381c0d52ab381c0d72ab381c0da2aab81c0dc2aab81c0de2aa3846a4e61a8ba869eef1a6bd0694fa1a3c006870619f43866f1810000000078b81c0d127cb81c0cb27fb81c0c7282381c0c5284b81c0c3287381c0c1289381c0bf28b381c0be28db81c0bc28fb81c0bb292381c0ba294381c0b8296b81c0b7299381c0b629bb81c0b429e381c0b32a0b81c0b22a3381c0b02a5b81c0af2a8381c0ad2aab81c0ac2acb81c0aa2af381c0a92b1381c0a72b3381c0a52b4b81c0a42b6b81c0a32b8381c0a22b9b81c0a12bb381c0a02bcb81c0a02bdb81c0a02bf381c0a02c0381c0a02c1b81c0a12c2b81c0a12c3b81c0a22c4b81c0a42c5b81c0a52c6b81c0a72c7b81c0a92c8381c0ac2c8b81c0af2c9b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13093 :=
  Segment.checked (readColumns 128 0x85381c02c283381c02b280b81c085428a8df8e0702150a2937ab81c0b359a150a29477381c0c964ac96484420a15b228172b81c028276381c028279381c02827c381c02827e381c028280b81c029282b81c029284b81c02a286381c02b287b81c02c289381c02d28ab81c02e28bb81c03028cb81c03128db81c03328e381c03528eb81c03728f381c03928fb81c03b28fb81c03d290381c040290381c04228fb81c04528fb81c04828f381c04b28eb81c04e28db81c05128d381c05528c381c05828b381c05c28a381c060289381c064288381c068287b81c06d286b81c071285b81c076284b81c07a284381c07f283381c084282381c089281b81c08e280b81c094280381c09927f381c09f27eb81c0a527db81c0ab27cb81c0b127bb81c0b827a381c0c0277b81c0c9272381c0d920000000000000000000000006128c5969d1692685b09816ea5c5c096171b81c095272b81c095273b81c096274381c096275381c097275b81c098276381c09a276b81c09b277381c09d277381c0a0277381c0a2277b81c0a5277381c0a8277381c0ac276b81c0b0276381c0b4275b81c0b9275381c0be274381c0c4272b81c0cc271381c0d72823dc60ced184398612e1185381c0de285b81c0db286381c0d8286381c0d6286b81c0d3286b81c0d0286b81c0ce286b81c0cb286b81c0c8286b81c0c6286b81c0c4286b81c0c1286b81c0bf286381c0bd286381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨68,72,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 14006 :=
  Segment.checked (readColumns 128 0x216e0702e4a14e0702dca14e0702d4a12e0702cca10e0702c4a0ee0702bca0ce0702b8a0ae0702b0a08e0702aca04e0702a4a02e0702a09fee07029c9fce0702949f8e0702909f4e0702909f2e07028c9eee0702889e8e0702889e4e0702849e0e0702849dae0702849d6e0702849d2e0702849cce0702849c8e0702849c0a116f2845b6a216ba8c5a4a4166294588a615daa05e2e0703689fae070358a0ae07034ca1ae070344a26e07033ca32e070334a3ce07032ca46e070328a50e070320a58e07031ca60e070318a68e070318a70e070314a76e070314a7ce070314a82e070314a88e070314a8ee070318a92e070318a96e07031ca9ce070320a9ee070324aa2e070328aa6e07032caa8e070334aaae070338aace070340aace070348aaee070350aaee070358aaee070360aaee070368aace070370aace01aab886a6e71a93ac6a0f01a73d4696fb1a44046890719fc3c66f1a1000000076b81c0d527b381c0cd27eb81c0c9281381c0c6283b81c0c3285b81c0c1288381c0c028a381c0be28c381c0bd28e381c0bb290b81c0ba293381c0b9295381c0b7297b81c0b629a381c0b529cb81c0b429f381c0b22a1b81c0b12a4381c0b02a6b81c0ae2a9381c0ad2abb81c0ab2adb81c0a92afb81c0a82b1b81c0a62b3b81c0a52b5b81c0a32b7381c0a22b8b81c0a22ba381c0a12bbb81c0a02bd381c0a02be381c0a02bfb81c0a02c0b81c0a02c2381c0a12c3381c0a22c4381c0a32c5381c0a52c6381c0a62c7381c0a82c7b81c0ab2c8b81c0ad2c9381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13071 :=
  Segment.checked (readColumns 128 0x86381c02d284381c02c281b81c086430acdfce0702150a2a37c381c085428a4de2e0702cd6685428a51cee070379ae283700a05d2e0700a09e0e0700a09eae0700a09f4e0700a09fee0700a4a06e0700a4a0ee0700a8a16e0700aca1ce0700b0a22e0700b4a28e0700b8a2ce0700bca30e0700c4a34e0700c8a36e0700d0a3ae0700d8a3ce0700e0a3ee0700e8a3ee0700f0a40e0700fca40e070104a40e070110a3ee07011ca3ee070124a3ce070130a38e070140a36e07014ca32e07015ca2ee070168a2ae070178a26e070188a22e070198a20e0701a8a1ce0701bca18e0701cca14e0701e0a10e0701f4a0ee070208a0ae07021ca08e070230a04e070244a00e07025c9fee0702709fae0702889f8e0702a09f4e0702b89f0e0702d49eae0702f09e2e0703149d4e0703448000000000000000000000000186a416627c5a69b16ca645bc9817025c5c6e07025c9cae07025c9cee07025c9d0e0702609d4e0702649d6e0702689d8e0702709dae0702789dae0702809dce0702889dce0702949dce0702a09dce0702ac9dae0702bc9dae0702cc9d6e0702dc9d4e0702f09d0e0703089cce0703249c8e070348a00fc182bc460ee818438c612e0185381c0dc285b81c0d9285b81c0d7286381c0d4286381c0d1286381c0ce286b81c0cc286b81c0c9286b81c0c7286b81c0c4286b81c0c2286381c0c0286381c0bd286381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨72,80,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13350 :=
  Segment.checked (readColumns 128 0x88b81c0b5288381c0b3288381c0b1287b81c0af287381c0ad286b81c0ab286381c0a9285b81c0a7284b81c0a6284381c0a5283381c0a4282b81c0a2281b81c0a1280b81c0a027fb81c0a027e381c0a027d381c09f27c381c09f27ab81c09f279381c09f278381c09f276b81c09f275381c09f274381c0a0272b81c0a0271381c0a126fa885b6a316b2905a0a61642a057aab10079b81c0db27eb81c0d8282b81c0d6286381c0d3289b81c0d228c381c0d028eb81c0cf291381c0cd293381c0cc295b81c0cb297b81c0cb299381c0ca29b381c0ca29cb81c0ca29e381c0ca29fb81c0ca2a0b81c0cb2a2381c0cb2a3381c0cc2a4381c0cd2a5381c0ce2a6381c0cf2a7381c0d02a7b81c0d12a8381c0d22a8b81c0d42a8b81c0d52a9381c0d72a9381c0d92a9381c0db2a8b81c0dc2a8b81c0de2a838469ee61a6ba8696ef1a4bd068cfa1a1c0067f0819cc4465921100000000077381c0d627b381c0d027e381c0cd281381c0ca283381c0c8285b81c0c6287b81c0c428a381c0c328c381c0c128eb81c0bf290b81c0be293381c0bc295b81c0ba298381c0b929a381c0b729cb81c0b529f381c0b32a1b81c0b12a4381c0af2a6b81c0ad2a9381c0ab2ab381c0a92adb81c0a72afb81c0a52b1b81c0a32b3381c0a12b5381c0a02b6b81c09f2b8381c09f2b9b81c09e2bb381c09e2bc381c09e2bdb81c09e2beb81c09f2c0381c0a02c1381c0a12c2381c0a22c3381c0a42c4381c0a52c5381c0a82c5b81c0aa2c6b81c0ac2c7381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 12940 :=
  Segment.checked (readColumns 128 0x21ae0700c0a12e0700bca0ae0700b8a00e07021d0e2d37d381c087438b4de8e0702cd6686430b11d6e070369aa2b36b8ac5c4e0700ac9d2e0700ac9e0e0700ac9eae0700ac9f4e0700ac9fce0700b0a04e0700b4a0ce0700b4a12e0700b8a18e0700c0a1ee0700c4a22e0700c8a26e0700d0a2ae0700d4a2ee0700dca30e0700e4a32e0700eca34e0700f4a36e0700fca36e070104a36e070110a36e070118a36e070124a34e070130a32e07013ca30e070148a2ce070154a2ae070164a26e070174a22e070180a1ee070190a1ae0701a0a16e0701b4a12e0701c4a0ee0701d8a0ce0701e8a08e0701fca06e070210a02e070224a00e0702389fce07024c9fae0702609f8e0702789f4e07028c9f2e0702a49eee0702b89eae0702d49e6e0702ec9e0e07030c9d6e070334800000000000000000000000176ab1642885a09d16ba6c5b8991702605c6e07025c9cae07025c9cee07025c9d2e07025c9d4e0702609d8e0702649dae0702689dce0702709dee0702749e0e07027c9e0e0702889e0e0702909e0e07029c9dee0702a89dee0702b89dce0702c89d8e0702d89d4e0702ec9d0e0703009cce07031c9c6e07033c9c0dc1853e0618ef186b9461ce0187b81c0dc288381c0d9288b81c0d5288b81c0d2289381c0cf289381c0cc289381c0c9289381c0c6289b81c0c4289381c0c1289381c0be289381c0bc289381c0b9288b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨72,80,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13151 :=
  Segment.checked (readColumns 128 0x218e0702e0a16e0702d8a16e0702d0a14e0702c8a12e0702c4a10e0702bca0ee0702b4a0ce0702aca0ae0702a8a06e0702a4a04e0702a0a00e0702989fce0702949f8e0702949f4e0702909f0e0702909eae0702909e6e0702909e0e0702909dce0702909d6e0702909d2e0702909cce0702949c6e0702949c0a616ea9c5b2a816aaa859eac163abc40001e8e07036c9fce070360a0ce070354a1ae07034ca28e070348a32e070340a3ce07033ca46e070338a50e070334a58e070330a60e070330a68e07032ca6ee07032ca76e07032ca7ce07032ca82e07032ca86e070330a8ce070330a90e070334a94e070338a98e070338a9ce07033caa0e070340aa2e070348aa4e07034caa6e070350aa8e070358aa8e070360aa8e070364aa8e07036caa8e070374aa6e01a93886a2e71a83ac69cf01a63d8692fb1a34046850819e4446631f100000000077b81c0d527bb81c0cf27eb81c0cb281b81c0c9284381c0c6286381c0c4288b81c0c328ab81c0c128cb81c0bf28f381c0be291b81c0bc293b81c0ba296381c0b9298b81c0b729b381c0b529db81c0b42a0381c0b22a2b81c0b12a5381c0af2a7b81c0ad2aa381c0ab2ac381c0a92aeb81c0a82b0b81c0a62b2b81c0a42b4b81c0a32b6381c0a22b7b81c0a12b9381c0a02bab81c0a02bc381c0a02bdb81c0a02beb81c0a02c0381c0a02c1381c0a12c2b81c0a22c3b81c0a32c4b81c0a42c5b81c0a62c6b81c0a82c7381c0aa2c8381c0ad2c8b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 12908 :=
  Segment.checked (readColumns 128 0x21ae0700b8a12e0700b0a0ae0702190c2b380381c085428a8df4e0702150a2a37a381c0b359a150a29475b81c0da6a0a0dae28171381c028274b81c028277b81c02827ab81c02827d381c02827f381c029281381c02a282b81c02b284381c02c285b81c02d287381c02e288381c02f289381c03128a381c03228ab81c03428bb81c03628bb81c03828c381c03a28cb81c03c28cb81c03f28cb81c04128cb81c04428c381c04628c381c04928bb81c04c28b381c04f28ab81c053289b81c056288b81c05a288381c05e287381c062286381c066285b81c06a284b81c06f284381c073283381c078282b81c07d281b81c082281381c087280b81c08c280381c09127f381c09727eb81c09c27e381c0a227d381c0a727cb81c0ad27bb81c0b327ab81c0ba278b81c0c2276381c0cc20000000000000000000000005c2b058ca1167a705aa9a16da605c097171381c096272381c096273381c096274381c096275381c097275b81c098276381c099276b81c09a277381c09c277b81c09e277b81c0a0277b81c0a3277b81c0a6277b81c0a9277381c0ad276b81c0b1276381c0b5275381c0ba274381c0c0273381c0c6271b81c0ce270370420af5183ba4612e2185381c0de285b81c0db286381c0d8286381c0d5286b81c0d2286b81c0cf287381c0cc287381c0c9287381c0c7287381c0c4287381c0c2286b81c0bf286b81c0bd286b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨72,80,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13651 :=
  Segment.checked (readColumns 128 0x87381c0b7286b81c0b5286b81c0b3286381c0b1285b81c0af285b81c0ad285381c0ab284b81c0a9284381c0a8283381c0a6282b81c0a5282381c0a3281381c0a2280381c0a127fb81c0a027eb81c09f27db81c09e27cb81c09e27b381c09e27a381c09d278b81c09d277381c09d276381c09d274b81c09d273381c09e271b81c09e2702785ba9f16ca805a6a1166288586a415d29841e6e07036c9fce070360a0ce070354a1ae07034ca26e070344a32e07033ca3ce070334a46e07032ca50e070328a58e070324a60e070320a68e07031ca6ee070318a76e070318a7ce070318a82e070318a86e070318a8ce070318a90e07031ca96e070320a9ae070320a9ee070324aa0e07032caa4e070330aa6e070334aa8e07033caaae070340aaae070348aace070350aace070358aace070360aaae070368aaae070370aa8e01a9b886a4e61a83ac69cf01a63d4692fb1a34046850819e4406671c1000000077381c0d427b381c0cf27db81c0cb280381c0c8282381c0c6284381c0c4286381c0c3288b81c0c128ab81c0c028cb81c0bf28eb81c0bd291381c0bc293381c0bb295b81c0b9298381c0b829ab81c0b729d381c0b629fb81c0b42a2381c0b32a5381c0b12a7b81c0af2a9b81c0ae2ac381c0ac2ae381c0aa2b0381c0a82b2381c0a72b3b81c0a62b5b81c0a52b7381c0a42b8b81c0a32ba381c0a32bb381c0a32bcb81c0a32be381c0a32bf381c0a32c0381c0a42c1381c0a52c2b81c0a62c3b81c0a82c4381c0aa2c5381c0ac2c6381c0ae2c6b81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12565 :=
  Segment.checked (readColumns 128 0x218e0700c8a10e0700c0a08e070221102f37fb81c087438b8df4e07021d0e2d379b81c0b45a21d0e2d475b81c0da6a8b0dae2c171381c02b274b81c02b277b81c02b27ab81c02b27d381c02c27f381c02c281381c02d283381c02d285381c02e286b81c02f288381c030289381c03228ab81c03328bb81c03528cb81c03628d381c03828e381c03a28eb81c03c28f381c03e28f381c04128fb81c04328fb81c04528fb81c04828f381c04b28f381c04e28eb81c05128db81c05428cb81c05828bb81c05b28ab81c05f289b81c063288b81c067287381c06b286381c06f285381c074284381c078283381c07d282381c082281b81c087280b81c08c27fb81c09127eb81c09627e381c09c27d381c0a127c381c0a727bb81c0ad27ab81c0b3279381c0ba277b81c0c2275b81c0cc2000000000000000000000000000632a059ea316b2805b69e1702745c4e0702709c8e0702709cae0702709cee0702749d0e0702789d2e07027c9d4e0702809d6e0702889d6e0702909d8e07029c9d8e0702a49d8e0702b09d6e0702c09d6e0702cc9d4e0702dc9d2e0702f09cee0703049cae07031c9c6e07033c9c0dc107ebe8606eb18338c610e0184b81c0dc285381c0d8285b81c0d5286381c0d2286b81c0cf286b81c0cc286b81c0ca287381c0c7287381c0c4287381c0c1287381c0bf287381c0bc287381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)

def b16 : Box := ⟨72,76,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 128 14031 :=
  Segment.checked (readColumns 128 0x85b81c0b9285381c0b7284b81c0b5284b81c0b4284381c0b2283b81c0b0283381c0ae282b81c0ac282381c0ab281381c0a9280b81c0a8280381c0a727f381c0a627e381c0a527db81c0a427cb81c0a327bb81c0a227ab81c0a1279b81c0a1278b81c0a0277381c0a0276381c0a0274b81c0a0273b81c0a0272381c0a0271381c0a026fa845b8a116c2885a8a316728c58ea515fa985d6e0703709f2e07035ca04e070350a14e070348a22e07033ca2ee070334a3ae070330a44e070328a4ee070324a56e07031ca5ee070318a66e070318a6ee070314a74e070314a7ce070310a82e070310a88e070314a8ce070314a92e070318a96e070318a9ae07031ca9ee070320aa2e070324aa6e070328aa8e070330aace070334aaee07033caaee070340ab0e070348ab0e070350ab0e070358ab0e070360ab0e070368aaee070374aaee01ab38c6a8e71a9bb06a2f11a73d8698fc1a4c086890919fc4466f1b100000073381c0db279b81c0cf27d381c0ca280381c0c7282381c0c4284b81c0c2286b81c0c0288b81c0bf28b381c0bd28d381c0bc28f381c0ba291b81c0b9293b81c0b8296381c0b7298b81c0b529b381c0b429db81c0b32a0381c0b22a2b81c0b02a5381c0af2a7b81c0ad2aa381c0ac2acb81c0aa2aeb81c0a92b0b81c0a72b2b81c0a52b4b81c0a42b6381c0a32b7b81c0a22b9381c0a12bab81c0a12bc381c0a02bdb81c0a02beb81c0a02c0381c0a02c1381c0a12c2b81c0a22c3b81c0a32c4b81c0a42c5b81c0a62c6381c0a72c7381c0aa2c8381c0ac2c8b81c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c128 : Segment b16 128 256 13051 :=
  Segment.checked (readColumns 128 0x87381c02e285381c02d282b81c086430b0e00e0702190c2b37db81c085428a8de8e0702cd6685428a51d8e070355aaca652cd6685428a59b628173381c028276b81c028279b81c02827c381c02827eb81c028280b81c029282b81c02a284b81c02a286381c02b288381c02c289381c02d28ab81c02f28bb81c03028cb81c03228db81c03328e381c03528eb81c03728f381c03928fb81c03b290381c03e290381c040290381c043290381c04528fb81c04828f381c04b28eb81c04e28e381c05228d381c05528c381c05928b381c05c28a381c060289381c064288381c068287b81c06d286b81c071285b81c076284b81c07b283b81c07f283381c084282381c08a281b81c08f280b81c09427fb81c09a27f381c09f27e381c0a527d381c0ab27c381c0b227b381c0b9279b81c0c1277381c0cb2000000000000000000000000006229459aa016a2745b49b16fa645c4e0702649c8e0702609cae0702649cee0702649d2e0702689d4e07026c9d6e0702709d8e0702789dae0702809dae0702889dce0702909dce07029c9dce0702a89dae0702b89dae0702c89d8e0702d89d4e0702ec9d2e0703009cee0703189cae0703389c0db181bd060aeb183b90610e0184b81c0dd285381c0da285381c0d7285b81c0d5285b81c0d2286381c0cf286381c0cd286381c0ca286381c0c8286381c0c5286381c0c3286381c0c0285b81c0be285b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish (Segment.join b16c0 b16c128 (by decide) (by decide)) (by decide)

def b17 : Box := ⟨76,80,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 128 14056 :=
  Segment.checked (readColumns 128 0x214e0702e8a14e0702e0a12e0702d8a10e0702d0a0ee0702c8a0ee0702c0a0ce0702b8a0ae0702b4a08e0702aca04e0702a8a02e0702a0a00e07029c9fce0702989fae0702949f6e0702909f2e07028c9f0e0702889ece0702849e6e0702809e2e0702809dee0702809dae0702809d4e07027c9d0e07027c9cae07027c9c6e0702809c0a016ea805b2a116b2845a0a216528c584a515c2a05e8e0703649fee070354a0ee07034ca1ce070340a2ae070338a36e070330a40e070328a4ae070324a54e07031ca5ce070318a64e070314a6ce070314a72e070310a7ae070310a80e070310a86e070310a8ce070310a92e070314a96e070314a9ae070318a9ee07031caa2e070320aa6e070324aaae070328aace070330aaee070334ab0e07033cab2e070344ab2e070348ab2e070350ab4e070358ab2e070364ab2e07036cab0e070374aaee01ab3906aae81a9bb46a2f21a7bdc698fd1a4c0c68b0a1a044866f1d100000077b81c0d227bb81c0cc27eb81c0c8281381c0c5283b81c0c2285b81c0c1287b81c0bf289b81c0bd28bb81c0bc28e381c0bb290381c0ba292381c0b8294b81c0b7297381c0b6299b81c0b529c381c0b329eb81c0b22a1381c0b12a3b81c0af2a6b81c0ae2a8b81c0ac2ab381c0ab2adb81c0a92afb81c0a82b1b81c0a62b3b81c0a52b5381c0a42b6b81c0a32b8b81c0a22ba381c0a12bb381c0a02bcb81c0a02be381c0a02bf381c0a02c0b81c0a12c1b81c0a12c2b81c0a22c4381c0a32c4b81c0a52c5b81c0a72c6b81c0a92c7b81c0ab2c8381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c128 : Segment b17 128 256 13038 :=
  Segment.checked (readColumns 128 0x87b81c02f285b81c02d283b81c02c281b81c086430acdfae0702150a2a37bb81c0b359a150a2a478381c0ca652cd6685428a55c8e06b8a49c6e0700a09d4e0700a09e0e0700a09eae0700a09f4e0700a49fee0700a4a06e0700a4a0ee0700a8a16e0700aca1ce0700b0a22e0700b4a28e0700b8a2ce0700bca30e0700c4a34e0700cca38e0700d0a3ae0700d8a3ce0700e0a3ee0700e8a40e0700f4a40e0700fca40e070104a40e070110a40e07011ca3ee070128a3ce070134a3ae070140a36e07014ca32e07015ca2ee07016ca2ae070178a26e070188a22e070198a1ee0701aca1ce0701bca18e0701d0a14e0701e0a10e0701f4a0ce070208a0ae07021ca06e070230a04e070248a00e07025c9fce0702749fae07028c9f6e0702a49f2e0702bc9eee0702d89e8e0702f89e0e07031c9d0e0703508000000000000000000000000018aa61672845aa9e16d2705be9b171381c09a272381c09a273381c09a273b81c09b274b81c09c275381c09d275b81c09e276381c0a0276381c0a2276b81c0a4276b81c0a7276b81c0aa276b81c0ad276b81c0b0276381c0b4275b81c0b9274b81c0be274381c0c4272b81c0cb271b81c0d52803e0606ee182b9860ee1184381c0de284b81c0db284b81c0d8285381c0d6285381c0d3285b81c0d0285b81c0cd285b81c0cb285b81c0c8285b81c0c6285b81c0c3285b81c0c1285b81c0bf285b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish (Segment.join b17c0 b17c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨64,80,224,256,77824,98304⟩ := (cutF 88064 (cutA 72 (cutB 240 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutB 240 (cutF 82944 b4_ok b5_ok) (cutF 82944 b6_ok b7_ok))) (cutA 72 (cutB 240 (cutF 93184 b8_ok b9_ok) (cutF 93184 b10_ok (cutA 68 b11_ok b12_ok))) (cutB 240 (cutF 93184 b13_ok b14_ok) (cutF 93184 b15_ok (cutA 76 b16_ok b17_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
