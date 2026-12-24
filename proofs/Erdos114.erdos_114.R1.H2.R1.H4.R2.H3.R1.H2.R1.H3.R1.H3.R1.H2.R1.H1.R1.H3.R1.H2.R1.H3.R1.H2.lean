import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
def b0 : Box := ⟨144,152,256,280,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13203 :=
  Segment.checked (readColumns 128 0x1f4e07032c9f6e0703209f8e0703149f8e0703089fae0703009fce0702f49fce0702e89fee0702e09fee0702d49fee0702cca00e0702c0a00e0702b8a00e0702aca00e0702a4a00e07029c9fee0702949fee07028c9fce0702849fae07027c9f8e0702749f6e0702709f4e0702689f2e0702649f0e07025c9eee0702589eae0702549e6e0702509e4e07024c9e0e0702489dce0702449d8e0702409d2e0702409cee07023c9cae07023c9c4e0702389be8e16d2385a88d165a345868d15da345e0e070371649037db81c0d854250e08e070354a16e070348a24e070338a30e07032ca3ce070320a46e070314a50e070308a5ae0702fca62e0702f4a6ae0702eca72e0702e4a7ae0702dca80e0702d8a88e0702d4a8ee0702d4a94e0702d0a9ae0702d0aa0e0702d4aa6e0702d4aaae0702d8ab0e0702d8ab4e0702dcab8e0702e4abce0702e8abee0702f0ac2e0702f8ac4e070300ac6e070308ac8e070310ac8e070318acae070320acae07032cacae070334acae07033cacae070344acae070350ac8e070358ac8e070360ac6e07036cac4e070374ac2e01afb8c6bce81ae3b86b4f41ac3e86ab011a942069f0f1a5469cae07035ce832774b81c0d0376381c0cc277b81c0c9278b81c0c7279b81c0c527b381c0c327c381c0c227d381c0c127e381c0c027fb81c0bf280b81c0be281b81c0be282b81c0bd283b81c0bd284b81c0bd285b81c0bc286b81c0bc287b81c0bc288b81c0bc28a381c0bb28b381c0bb28cb81c0ba28f381c0b9292381c0b8299b81c0b829fc3e1ee0702dce8d1389b81c0b63a645a2ce0702d4ea3188c381c0b43aab81c0b32acb81c0b22aec7a3ce0702c4ec12090381c0b03b248a44e0702bcecf2391b81c0af3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12974 :=
  Segment.checked (readColumns 128 0x88b81c09c4e15ce20e0702693454387b81c0994c948e1ce070261304f386b81c0974b934e16e0702592c4b384b81c0954a924e0ee0702512847382381c0ba5d24d2645480b81c0b95ca49244447eb81c0b95ca45224247cb81c0cd66ae57291489055e8e0703599240376381c0dc658fcda03e16d0f45c6e0700f09d0e0700f09d8e0700ec9e0e0700ec9e8e0700ec9f0e0700ec9f6e0700ec9fee0700f0a04e0700f0a0ae0700f4a10e0700f4a16e0700f8a1ce0700fca22e070100a26e070108a2ce07010ca30e070110a36e070118a3ae070120a3ee070128a42e070130a46e070138a4ae070140a4ee07014ca50e070154a4ee070160a4ce07016ca4ae070178a46e070188a40e070194a3ce0701a4a34e0701b4a2ee0701c0a26e0701d4a20e0701e4a18e0701f4a12e070208a0ce07021ca06e07022ca00e0702449fae0702589f4e07026c9eee0702849eae07029c9e4e0702b49e0e0702cc9dae0702e89d4e070308a732173b81c0cc39e459c0db29ec346790819dc0c674fe19cbe8670f619bbcc66af119a3bc666ed198bb0660eb1973a865ae9195ba0652e8193ba064ae8191ba0642e818fba4638ea18d3ac62eec18a3b4622ee186bc4610f4180be44000000000001aacf16fb245c0c81703205c0c917032c5c0ce1703445c0d5170370400001d8e0178381c0dc279b81c0d827ab81c0d527bb81c0d127cb81c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨152,160,256,280,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13105 :=
  Segment.checked (readColumns 128 0x7b381c0ce27bb81c0cb27c381c0c827cb81c0c527d381c0c227d381c0c027db81c0bd27e381c0ba27e381c0b827eb81c0b527eb81c0b327f381c0b027f381c0ae27f381c0ab27f381c0a927f381c0a627f381c0a427eb81c0a327e381c0a127e381c09f27db81c09d27d381c09c27cb81c09a27c381c09927b381c09727ab81c09627a381c095279381c094278381c093277381c092276381c091275381c090274381c08f273381c08f271b81c08e2702385ba8e16c2345a48d164a345828c15ca345e6e07036d608f37eb81c0d753a4ce0ce070350a1ae070344a28e070338a34e070328a3ee07031ca48e070310a52e070304a5ce0702f8a64e0702f0a6ce0702e4a74e0702dca7ce0702d8a84e0702d4a8ae0702d0a92e0702cca98e0702cca9ee0702ccaa4e0702ccaa8e0702d0aaee0702d0ab2e0702d4ab6e0702d8abae0702dcabee0702e4ac2e0702ecac4e0702f4ac6e0702fcac8e070304acae07030cacce070314acce07031cacee070328acee070330acee070338acee070340acee07034cacce070354acce07035cacae070368ac8e070370ac6e01b13886c0e71afbb06baf21adbe06b0ff1ab4186a50e1a7461cce070354e8f2374b81c0cf376381c0cb277b81c0c8278b81c0c6279b81c0c427ab81c0c227bb81c0c127d381c0c027e381c0bf27f381c0be280381c0bd281381c0bd282381c0bc283381c0bc284381c0bc285381c0bb286381c0bb287381c0bb288381c0bb289381c0bb28a381c0ba28b381c0ba28d381c0b928f381c0b8293381c0b829b381c0b72a144622e0702d8e93148a381c0b53a745e2ee0702d0ea7198cb81c0b33abc6e36e0702c8eb71d8eb81c0b13afc7e3ee0702c4ec52190b81c0b03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13087 :=
  Segment.checked (readColumns 128 0x220e0702793c5b388381c09c4e160e1ee07026d3656387381c09a4d14ce1ae0702653251386381c0974b938e14e0702592c4c384381c0954a928e0ce0702e974944a121206e0702e974944a11d200e0702e97493499151f8e0703359ab95ca49244357c381c0d163908de4e0703619041375b81c0dd658fcda23e16e0f85c6e0700f49d0e0700f49d8e0700f09e0e0700f09e8e0700f09eee0700f09f6e0700f09fce0700f0a04e0700f4a0ae0700f4a10e0700f8a16e0700fca1ae070100a20e070104a26e070108a2ae070110a30e070114a34e07011ca38e070120a3ce070128a40e070130a44e07013ca48e070144a4ce07014ca4ee070158a4ee070164a4ce070170a4ae07017ca46e070188a42e070198a3ce0701a4a36e0701b4a2ee0701c4a28e0701d4a20e0701e4a18e0701f8a12e070208a0ce07021ca04e0702309fee0702449f8e0702589f4e0702709eee0702889e8e07029c9e4e0702b89dee0702d09dae0702f0a692a75381c0c439d479cce070338e791319ec306790619dc04674fc19cbdc670f419bbc466cef19a3b4666eb1993a8660e8197ba065ae7195b98654e619439864ce5192398644e618fb9863ae718db9c630e818b3a4626eb187bb4616ef1833c8600f610000000000006b3485c0cc17032c5c0cc1703345c0d017034c5c0d7170378400001d2e0176b81c0dc278381c0d8279b81c0d527ab81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨144,152,280,304,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 12736 :=
  Segment.checked (readColumns 128 0x71381c0d9273b81c0d3274b81c0ce276381c0cb276b81c0c7277b81c0c4278381c0c1279381c0be279b81c0bb27a381c0b827a381c0b527ab81c0b227b381c0b027b381c0ad27b381c0ab27b381c0a927ab81c0a727ab81c0a527a381c0a327a381c0a1279b81c09f279381c09e278b81c09c278381c09b277b81c099277381c098276381c097275381c096274b81c095273b81c094272b81c093271b81c0932702485ba9116c2445a4901652405848f15d23c5e0e070371629137db81c0d854250e08e070354a18e070344a26e070338a32e070328a3ee070318a48e070308a52e0702fca5ce0702eca64e0702e0a6ce0702d4a74e0702c8a7ce0702c0a84e0702bca8ae0702b8a92e0702b4a98e0702b4a9ee0702b4aa4e0702b4aaae0702b4aaee0702b8ab4e0702bcab8e0702c0abce0702c4ac0e0702ccac4e0702d4ac6e0702dcacae0702e4acce0702ecacee0702f8ad0e070300ad0e070308ad2e070314ad2e07031cad4e070324ad4e070330ad4e070338ad4e070344ad2e070350ad2e070358ad0e070364acee07036cacce070378acae11b23986c4eb1b0bc86bef91aec006b5071abc45c8e070358ea71a74381c0cf3a6c8dd6e070328e8d2e76b81c0c6377b81c0c3278b81c0c1279b81c0bf27ab81c0bd27bb81c0bc27cb81c0bb27db81c0ba27eb81c0b927f381c0b9280381c0b8281381c0b8282381c0b8283381c0b7284381c0b7284b81c0b7285b81c0b8286381c0b8287381c0b9287b81c0b9288381c0b9289381c0ba28a381c0ba28b381c0ba28c381c0ba28e381c0ba2a14a6531188b81c0ba4a54562ae0702e4ea1188c381c0b93aac6a34e0702e0eb31c8e381c0b83aec7a3ce0702dcec12090381c0b73) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13736 :=
  Segment.checked (readColumns 128 0x84b81c09f4f974e12e0702753a5a384b81c09c4e15ce10e07026d3655383b81c0994c948e0ce0702613050382b81c0bc5e25d2e4e481b81c0bb5da592c4c480b81c0bb5da552a4a47f381c0cd66ae974944a1215f6e0703359aba5d251284757bb81c0d263114de4e0703618e44376381c0dd65108da04116c9005c4e0701009cce0700fc9d4e0700f89dce0700f89e4e0700f89eae0700f89f0e0700f89f8e0700f89fee0700f8a04e0700fca0ae0700fca10e070100a14e070104a1ae070108a1ee07010ca24e070110a28e070118a2ee07011ca32e070124a36e07012ca3ae070134a3ee07013ca42e070144a46e07014ca48e070158a4ae070160a4ae07016ca4ce070178a4ce070184a4ae070190a48e0701a0a42e0701b0a3ae0701bca32e0701cca2ae0701e0a22e0701f0a1ae070200a14e070214a0ce070228a06e07023c9fee0702509f8e0702689f2e07027c9ece0702949e6e0702ac9e0e0702c8a7b2a76b81c0b93a0c85d6e070304e871973b81c0cb3a2441c0db2a2c2068b021a23f0686f61a13c8682ee1a0ba8680e819fb9467ae319e384676e019d380670e070378a6ee070374a6ce070370a68e070370a64e07036ca62e07036ca5ee07036ca5ae07036ca56e07036ca52e07036ca4ee07036ca4ae07036ca46e07036ca42e070370a3ce070370a36e070374a30e070374a2ae070378a26e018838061ae0184b8060ce2181b8c5fee517e3985eee910000000703645c0d71703645c0dd100000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨152,160,280,304,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 12540 :=
  Segment.checked (readColumns 128 0x1c4e0703589cae0703409d0e0703309d4e0703209d8e0703149dae0703049dee0702f89e0e0702ec9e2e0702e09e4e0702d49e6e0702cc9e6e0702c09e6e0702b89e6e0702ac9e6e0702a49e6e07029c9e6e0702949e4e07028c9e4e0702849e2e0702809e2e0702789e0e0702709dee07026c9dae0702649d8e0702609d6e07025c9d2e0702589cee0702549cae0702509c6e07024c9c09316fa485b69116b24459e90163a405808f15c2405e4e07036d5c9237eb81c0d852258e0ce070350a1ae070344a28e070334a34e070324a40e070314a4ae070304a54e0702f8a5ee0702e8a66e0702dca70e0702d0a78e0702c4a80e0702bca86e0702b8a8ee0702b4a94e0702b0a9ae0702b0aa0e0702b0aa6e0702b0aace0702b0ab2e0702b4ab6e0702b8abce0702bcac0e0702c0ac4e0702c8ac6e0702d0acae0702d8acce0702e0acee0702e8ad0e0702f4ad2e0702fcad4e070304ad6e070310ad6e070318ad6e070324ad6e07032cad6e070338ad6e070340ad6e07034cad6e070354ad4e070360ad2e07036cad0e070374acee01b33946c8ea1b1bc46c2f81afbfc6bb071acc41cae070350ead1974381c0ce3a8c85d6e070324e972a76b81c0c539f4e9dee070308de2e0703009e6e0702f89eae0702f09eee0702ec9f2e0702e89f4e0702e49f8e0702e49fce0702e0a00e0702e0a04e0702dca08e0702dca0ae0702dca0ee0702d8a12e0702d8a14e0702dca18e0702dca1ae0702dca1ce0702e0a1ee0702e0a20e0702e4a24e0702e4a26e0702e4a28e0702e8a2ce0702e8a30e0702e8a8d2c9647e3f1389b81c0b95a6c5a2ce0702e4ea5198cb81c0b93abc6e36e0702e0eb71d8eb81c0b83) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13842 :=
  Segment.checked (readColumns 128 0x212e0702854262384381c0a05017ce10e0702793c5c384381c09d4e964e0ee0702f97c9b4d95920ce0702f57a9a4d15120ae0702f57a994c949208e0702f178984c13d204e0702f178974b935200e0702ed76964b12d1fae0703399cc562aed76954a9259f4e07033d864837b381c0d562118de2e0703658c45375381c0de6510cda04216d9045c4e0701049cce0701009d4e0700fc9dce0700fc9e2e0700fc9eae0700fc9f0e0700fc9f6e0700fc9fce0700fca02e070100a08e070100a0ee070104a12e070108a18e07010ca1ce070110a22e070114a26e07011ca2ae070120a30e070128a34e07012ca38e070134a3ce07013ca40e070148a42e070150a46e070158a46e070164a48e070170a48e07017ca48e070188a48e070194a46e0701a4a42e0701b0a3ae0701c0a32e0701d0a2ae0701e0a22e0701f4a1ae070204a12e070218a0ce07022ca04e0702409fee0702549f8e0702689f2e0702809ece0702989e6e0702b09e0e0702cca7d2776b81c0bb3a0c7dd4e07030ce871773381c0cd3a243868b071a2404688fa1a1bd4684f01a0bb0680e919fb9867ce419eb88678e019db80674e070378a70e070374a6ee070370a6ce07036ca68e07036ca64e070368a62e070368a5ee070364a5ae070364a56e070364a52e070364a50e070364a4ae070364a46e070368a42e070368a3ce07036ca36e07036ca30e070370a2ce070374a26e070374a20e070378a1ae018538060ee0182380600e217eb8c5f2e517ab9c40000001c0dc17036c5c0de10000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨144,152,304,328,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 12028 :=
  Segment.checked (readColumns 128 0x1b6d01703245c6e0703109cce0702fc9cee0702f09d0e0702e49d2e0702d89d4e0702cc9d4e0702c09d4e0702b89d6e0702ac9d6e0702a49d4e07029c9d4e0702949d4e07028c9d2e0702889d0e0702809cee07027c9cce0702749cae0702709c6e07026c9c09a1702645ba9816ca5c5aa96167a5458e9415fa5057094178381c0dc56a5cdf6e070364a08e070354a16e070348a24e07033ca30e07032ca3ce07031ca48e07030ca52e0702f8a5ce0702e4a66e0702d0a6ee0702bca76e0702b0a7ee0702a8a86e0702a0a8ee07029ca94e070298a9ae070298aa0e070298aa6e070298aace07029cab2e0702a0ab8e0702a0abce0702a8ac0e0702acac4e0702b4ac8e0702bcacce0702c4acee0702ccad0e0702d8ad4e0702e0ad6e0702e8ad6e0702f4ad8e0702fcadae070308adae070314adce07031cadce070328adce070334adce07033cadae070348adae070354ad8e070360ad8e07036cad6e070374ad4e11b4b986ceec1b33cc6c8fb1b14086c10b72381c0d63aec51d0e070338eb31b75381c0c83aac89dae070310ea12a77b81c0c03a4ccde2e0702f4de6e0702e89eae0702e09ece0702dc9f0e0702d49f4e0702d09f6e0702cc9f8e0702c89fce0702c89fee0702c8a02e0702c8a04e0702c8a06e0702c8a0ae0702c8a0ce0702c8a0ee0702cca10e0702cca12e0702d0a14e0702d4a16e0702d4a18e0702d8a1ae0702e0a1ae0702e4a1ae0702e8a1ae0702eca1ae0702f0a1ae0702f0a8f2e87381c0bd3a74921ee0702f4ea71b89381c0bd3ac47238fe7f381c0bd4) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 14260 :=
  Segment.checked (readColumns 128 0x81b81c0c26128d4665481381c0c160a854262481381c0c06027d3e5e480b81c0bf5fa793c5c480b81c0bf5fa753a59480381c0be5f26d365647fb81c0bd5ea69345447f381c0cf67b198cbd5ea65325267e381c0c85f940df4e0703357e4e37c381c0d160130deae070355844a378381c0d962920dd6e07037590473679185b0451701105cae07010c9d0e0701089d8e0701089dee0701049e4e0701049eae0701049f0e0701049f6e0701049fce070108a00e070108a06e07010ca0ce07010ca10e070110a14e070114a1ae070118a1ee070120a22e070124a26e07012ca2ae070130a2ee070138a32e070140a36e070148a3ae070150a3ce07015ca3ee070164a3ee070170a40e07017ca40e070188a3ee070194a3ee0701a4a3ce0701b0a38e0701c0a34e0701cca30e0701dca2ae0701eca24e0701fca1ae070210a12e070224a0ae070238a04e07024c9fce0702609f6e0702789eee070290a7b317a381c0aa3a14a9e2e0702c4e8b2377381c0b83a3c75d6e070304e931673b81c0cb3a5435c0db2a5c14694ff1a53e0692f21a4bb0690e81a3b9468ee21a338068ae070378a88e070370a86e07036ca84e070364a82e070360a7ee07035ca7ce070358a7ae070354a76e070350a74e07034ca70e07034ca6ce070348a6ae070348a66e070344a62e070344a5ee070344a5ae070344a56e070348a50e070348a4ce07034ca46e07034ca40e070350a3ce070354a36e070358a30e07035ca2ae070360a26e070364a20e070368a1ae07036ca14e070370a0ee070374a08e070374a00e0703789fae017d3805ece01793805d4e51000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨152,160,304,328,73728,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 11870 :=
  Segment.checked (readColumns 128 0x1b4ce17031c5c4e0703049c8e0702f89cae0702e89cce0702dc9cee0702d09d0e0702c49d0e0702bc9d0e0702b09d0e0702a89d0e0702a09d0e0702989d0e0702909cee0702889cce0702849cae07027c9c8e0702789c6e0702709c4e07026c9c09a16f2645b69816ba5c5a4961662585889515ea5056a95179381c0db54a64dfae070360a0ae070354a1ae070344a26e070338a34e07032ca3ee07031ca4ae07030ca54e0702f8a5ee0702e8a68e0702d0a70e0702bca7ae0702aca82e0702a0a88e07029ca90e070298a96e070294a9ee070294aa4e070294aaae070294ab0e070298ab4e070298abae07029cabee0702a4ac2e0702a8ac8e0702b0acae0702b8acee0702c0ad0e0702c8ad4e0702d4ad6e0702dcad8e0702e8adae0702f0adce0702fcadce070304adee070310adee070318adee070324adee070330adee07033cadee070344adee070350adce07035cadae070368adae070374ad8e01b5b946d2eb1b43cc6ccfa1b24086c50c72381c0d43afc4dd0e070330eb91a75b81c0c73ac485dae070308ea92877b81c0bf3a74bde2e0702f0e853d79b81c0b937ab81c0b727bb81c0b627cb81c0b427d381c0b327db81c0b227eb81c0b127f381c0b127fb81c0b1280b81c0b1281381c0b1281b81c0b1282b81c0b1283381c0b1283b81c0b2284381c0b2284b81c0b3285381c0b4285b81c0b4285b81c0b5286381c0b7286381c0b8286381c0b9286381c0ba285b81c0bb285b81c0bc285b81c0bc2a54b216e0702f4ea12485b81c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 14184 :=
  Segment.checked (readColumns 128 0x81b81c0b5511ace04e0702d94c67381381c0b855190e02e0702e55a61380381c0bc58178e00e0702f9665b37fb81c0c15a960dfce0703156c5637eb81c0c85c14cdf6e070331745137cb81c0d05e13cdeee07034d7c4d37a381c0d76012cddee070369884a374b81c0de64120d9e4716c9185c045172b81c044274381c043275b81c043277381c042278b81c04227a381c04227bb81c04227d381c04227eb81c04327fb81c043281381c044282381c044283b81c045284b81c046286381c047287381c049288381c04a289381c04b28a381c04d28b381c04f28c381c05128d381c05328db81c05528eb81c05828eb81c05a28f381c05d28f381c06028f381c06328eb81c06628eb81c06928e381c06d28d381c07028c381c07428b381c07828a381c07c288b81c080286b81c085284b81c08a282b81c08f280b81c09427f381c09927d381c09f27bb81c0a529f4bde8e0702ace852878381c0b23a2c89dae0702e8e8f1b75381c0c23a4c51cce070334e950b1a5410694fd1a4bd8692f01a43ac690e71a3b9068ce11a2b80688e070374a86e07036ca84e070368a82e070360a80e07035ca7ee070358a7ce070354a78e070350a76e07034ca72e070348a70e070344a6ce070344a68e070340a66e070340a62e070340a5ee070340a5ae070340a54e070340a50e070344a4ae070344a46e070348a40e070348a3ce07034ca36e070350a30e070354a2ae070358a24e07035ca20e070360a1ae070364a14e070368a0ee07036ca08e070370a00e0703749fae0703789f4e017b3805e4e01773805c4e010000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨144,152,328,352,73728,77824⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 12692 :=
  Segment.checked (readColumns 128 0x1a8cc16db0c5bebd1702e45c4e0702d49c6e0702c89c8e0702bc9c8e0702b09c8e0702a49c8e07029c9c8e0702949c8e07028c9c6e0702849c4e07027c9c09d17026c5bc9a16e2605b29716b2585a294165a4c5889215ea485e2e070371689337e381c0d856250e08e0703554898386381c0d2289381c0ce28cb81c0ca28f381c0c6292381c0c2294b81c0bd297381c0b7299b81c0af29bb81c0a729e381c0a12a0381c09d2a2381c09b2a4381c0992a5b81c0982a7b81c0982a9381c0992aab81c09a2abb81c09b2ad381c09d2aeb81c09e2afb81c0a02b1381c0a12b2381c0a32b3381c0a62b3b81c0a82b4b81c0ab2b5381c0ae2b6381c0b02b6b81c0b32b7381c0b62b7b81c0b92b8381c0bb2b8381c0be2b8b81c0c12b8b81c0c42b8b81c0c72b9381c0ca2b9381c0cd2b8b81c0d02b8b81c0d32b8b81c0d62b8381c0da2b8381c0dd2b7b806dce51b6bb06d8f31b53ec6d10472381c0d43b342dd0e07032cec91175b81c0c43b1459dce0702fcebf1b78b81c0bb3ae481e6e0702dceb1257ab81c0b33aa4a9f0e0702c0e9f307d381c0ae3a44e5f8e0702acdfae0702a49fee0702a0a00e070298a04e070294a06e070290a08e07028ca0ae070288a0ce070288a0ee070288a0ee070288a10e07028ca10e070290a12e070294a14e07029ca14e0702a0a16e0702a8a16e0702b0a16e0702bca18e0702c4a18e0702cca18e0702d4a16e0702dca16e0702e4a8d2e85381c0bb3a649e12e0702f0ea32184381c0bd3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 15088 :=
  Segment.checked (readColumns 128 0x202e0702e5466b380381c0bb539a0dfee0702f9546537f381c0c056988dfae07030d5e5f37e381c0c559170df6e070321685a37d381c0cb5b95cdf2e070339725537bb81c0d15d94cdeae0703517c51379b81c0d76093cddee070369884e375381c0dd64130d9e4b16c1245c048171b81c048273381c047274b81c046276381c046277b81c045279381c04527ab81c04527bb81c04527d381c04527eb81c04527fb81c046281381c046282381c047283b81c048284b81c049285b81c04a287381c04b288381c04d289381c04e28a381c05028bb81c05228cb81c05328db81c05628eb81c05828f381c05a28fb81c05d290381c060290b81c063290b81c066290b81c069290b81c06c290b81c070290381c07328fb81c07728e381c07b28cb81c07f28ab81c08329d4ba22e07021ce812986b81c08c3a249a10e070244e912382381c0963a548a00e07026ce97207db81c0a13a6c75eee07029ce9d1a7a381c0ae3a7c5de0e0702d8ea11276381c0be3a8c31d0e070324ea50570368aa4fd1a93d86a4f01a8ba86a2e61a83886a0e01a7b81c0dc2a7381c0da2a6b81c0d82a6381c0d62a5b81c0d42a5381c0d22a4b81c0d12a4381c0cf2a3b81c0ce2a3381c0cc2a2381c0cb2a1b81c0ca2a0b81c0c929fb81c0c829f381c0c829e381c0c729d381c0c629c381c0c629b381c0c629a381c0c6298b81c0c6297b81c0c7296381c0c7294b81c0c8293b81c0c9292381c0ca290b81c0cb28f381c0cd28db81c0ce28c381c0cf28ab81c0d1289381c0d3287b81c0d4285b81c0d6284381c0d8282b81c0d9280b81c0db27f381c0dc27d381c0dd27b381c0de2793805dae0174b805c8e0100000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨144,152,328,352,77824,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 12410 :=
  Segment.checked (readColumns 128 0x1aac416d2f45b8b916f2d45beb21702bc5c0ac1702a85bea716fa945bca316ea885b8a016d2785b09d16aa6c5a29a16626458c97160a5857496178b81c0dc57a60df8e070361469e382b81c0d5286381c0d2289b81c0cf28d381c0cb28fb81c0c8292b81c0c4295381c0bf297b81c0ba29a381c0b529cb81c0af29eb81c0a92a0b81c0a42a2b81c0a02a4b81c09e2a6b81c09c2a8381c09c2a9b81c09c2ab381c09d2acb81c09e2ae381c09f2af381c0a02b0b81c0a22b1b81c0a32b2b81c0a52b3b81c0a82b4b81c0aa2b5b81c0ad2b6381c0af2b6b81c0b22b7b81c0b52b8381c0b72b8b81c0ba2b8b81c0bd2b9381c0c02b9b81c0c22b9b81c0c52b9b81c0c82b9b81c0cb2b9b81c0ce2b9b81c0d12b9b81c0d42b9381c0d72b9381c0db2b8b81c0de2b83846dee71b73b46daf51b63f06d50572381c0d43b4431d0e070328ecd1376381c0c43b1c61dee0702f8ec11d78b81c0ba3aec89e8e0702d8eb5277b381c0b33aacb5f0e0702c0ea1337db81c0ad3a34f9f8e0702acdfce0702a4a00e07029ca02e070294a06e070290a08e07028ca0ae070288a0ce070284a0ee070280a10e070280a12e070284a14e070288a14e070288a16e070290a18e070294a18e070298a1ae0702a0a1ae0702a8a1ae0702b4a1ae0702bca1ae0702c8a1ae0702d0a1ae0702d8a18e0702dca952f86381c0b93a84a216e0702ecea92285381c0bc3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 14923 :=
  Segment.checked (readColumns 128 0x81381c0b8511a0e02e0702e94a6537fb81c0bd54188dfce070301565f37eb81c0c257170df8e070315605937db81c0c85995cdf4e07032d6a5537cb81c0ce5b948deee070345745037ab81c0d45e938de6e07035d804d377b81c0da6192cdd4e07037590493671205ae471701185c6e0701149cce0701109d2e07010c9d8e07010c9dce07010c9e2e0701089e8e0701089ece0701089f2e0701089f8e07010c9fce07010ca00e070110a06e070114a0ae070118a10e07011ca14e070120a18e070124a1ce070128a20e070130a24e070138a28e07013ca2ce070144a30e07014ca34e070158a36e070160a38e07016ca38e070178a3ae070184a3ae070190a3ae07019ca38e0701a8a36e0701b8a34e0701c4a30e0701d4a2ce0701e4a28e0701f4a22e070204a1ae070218a14e07022ca7f2f83b81c08f3a24aa06e070250e8f277fb81c09a3a4c91f6e070280e97217bb81c0a63a6479e8e0702b4e9d1978381c0b53a7c55d8e0702f8ea10f74381c0c83a841dc0da2a8bfc6a2f91a83c86a0ed1a83a069ee51a7b8469ce01a6b81c0dc2a6b81c0da2a6381c0d82a5b81c0d62a5381c0d52a4b81c0d32a4381c0d12a3381c0d02a2b81c0cf2a2381c0cd2a1381c0cc2a0b81c0cb29fb81c0cb29eb81c0ca29e381c0c929d381c0c929c381c0c829b381c0c829a381c0c8298b81c0c8297b81c0c9296381c0c9295381c0ca293b81c0cb292381c0cc290b81c0cd28f381c0ce28db81c0cf28cb81c0d028ab81c0d2289381c0d3287b81c0d5286381c0d7284b81c0d8282b81c0da281381c0db27f381c0dc27db81c0dd27bb81c0de2793805dce0174b805c8e0100000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨152,160,328,352,73728,77824⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 12565 :=
  Segment.checked (readColumns 128 0x67b345b2c216e2f05beb81702d05c0b1171381c0ad271381c0ab271381c0a8271381c0a6271381c0a42702885c0a016fa785bc9c16e26c5b49916ba605a6961672545909416124c57492179b81c0db58a50dfae0703615096383381c0d4286b81c0d128a381c0ce28d381c0ca290381c0c6292b81c0c2295381c0bd297b81c0b829a381c0b129c381c0aa29eb81c0a42a0b81c09f2a2b81c09c2a4381c09a2a6381c0992a8381c0982a9b81c0982ab381c0992acb81c09b2adb81c09c2af381c09d2b0381c09f2b1b81c0a02b2b81c0a32b3b81c0a52b4381c0a82b5381c0aa2b6381c0ad2b6b81c0b02b7381c0b22b7b81c0b52b8381c0b82b8b81c0bb2b9381c0be2b9381c0c12b9b81c0c42b9b81c0c72b9b81c0ca2b9b81c0cd2b9b81c0d02b9b81c0d32b9381c0d62b9381c0d92b8b81c0dc2b83806e0e51b73b06daf41b63f06d50472381c0d23b442dd0e070324ecd1176381c0c33b2459dee0702f8ec31a78b81c0b93af47de8e0702d8eb7237b381c0b23abca1f2e0702bcea72d7db81c0ad3a6ccdfae0702a8dfce0702a0a00e070298a02e070294a06e070290a08e070288a0ae070284a0ce070284a0ee070280a10e070280a10e070280a12e070284a12e070288a12e07028ca14e070294a14e070298a16e0702a0a16e0702aca16e0702b8a16e0702c0a16e0702c8a16e0702d0a16e0702d8a14e0702e0a12e0702e8a912c84381c0bb3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 14955 :=
  Segment.checked (readColumns 128 0x206e0702e53272380b81c0bc4e9b8e00e0702f9426b37f381c0c15219cdfae07030d506437e381c0c655984df6e0703215c5e37d381c0cb58170df2e070335665937c381c0d05b15cdece070349725537a381c0d55e14cde4e0703617e51377381c0db6193cdd2e070379904e3679305b04b1701285c6e0701249cce0701209d2e07011c9d6e07011c9dce0701189e2e0701189e8e0701189ece0701189f2e0701189f6e0701189fce07011ca00e07011ca06e070120a0ae070124a10e070128a14e07012ca18e070130a1ce070138a22e07013ca26e070144a2ae07014ca2ee070150a32e070158a36e070164a38e07016ca3ae070178a3ce070184a3ce070190a3ce07019ca3ce0701a8a3ce0701b4a3ce0701c4a3ae0701d0a36e0701e0a32e0701f0a2ce070200a24e070210a1ee070220a7d2c85b81c08d3a1ca20ee070248e8d2481b81c0973a4c85fee070270e971f7db81c0a23a6475eee0702a4e9d1979b81c0b03a7c59dee0702dcea11175b81c0c03a842dcee07032cea3031a8bf06a2f51a8bb86a0e91a83906a0e11a7b81c0de2a7381c0dc2a7381c0d92a6b81c0d72a6381c0d52a5b81c0d32a5381c0d12a4b81c0d02a4381c0ce2a3381c0cd2a2b81c0cb2a2381c0ca2a1381c0c92a0b81c0c829fb81c0c729eb81c0c629db81c0c629d381c0c529c381c0c529ab81c0c4299b81c0c5298b81c0c5297381c0c5295b81c0c6294b81c0c6293381c0c7291b81c0c8290381c0c928f381c0cb28db81c0cc28c381c0ce28ab81c0cf288b81c0d1287381c0d3285b81c0d4284381c0d6282381c0d8280b81c0da27eb81c0db27d381c0dd27b381c0de278b805dae01743805c4e010000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨152,160,328,352,77824,81920⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 12320 :=
  Segment.checked (readColumns 128 0x6930c5aebc16cae05b6b416e2c45baae16eaac5baa916e29c5b6a516d28c5b2a116ba7c5aa9e16927059e9b1652645889815f25c56c97179b81c0db55a68dfce07035ca0ce070350a1ce070344a2ae070338a36e07032ca42e07031ca4ce070310a56e0702fca60e0702eca6ae0702d8a74e0702c0a7ce0702aca84e070298a8ce070288a94e07027ca9ce070274aa2e07026caa8e07026caaee070270ab4e070274abae070278ac0e07027cac4e070284ac8e070288acee070290ad0e07029cad4e0702a4ad8e0702b0adae0702bcadee0702c4ae0e0702d0ae2e0702dcae4e0702e4ae6e0702f0ae6e0702fcae8e070308ae8e070314aeae070320aeae07032caeae070338aeae070344ae8e070350ae8e07035cae8e070368ae6e070374ae4e11b8b9c6e0ed1b7bd46dcfd1b6419cae070348ed50c74b81c0c93b4449d8e07030cecb1777b81c0bd3b1c71e4e0702e4ec1217ab81c0b53ae499eee0702c8eb12b7cb81c0af3aa4c1f6e0702b0e9d377eb81c0aa37fb81c0a7280b81c0a6281381c0a4282381c0a3282b81c0a1283381c0a0283b81c0a0284381c09f284b81c09f285381c09f285381c0a0285b81c0a1285b81c0a2286381c0a3286381c0a5286b81c0a6286b81c0a9286b81c0ac286b81c0ae286b81c0b0286b81c0b3286381c0b5286381c0b62a1cde16e0702e0e992d85381c0ba3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 14827 :=
  Segment.checked (readColumns 128 0x208e0702e1306f381381c0bb4e1ace02e0702f5406737fb81c0c051990dfce0703094c6137eb81c0c554978df8e07031d585b37db81c0ca57964df2e070335645637c381c0cf5a950deee070349705237ab81c0d55d940de4e0703617c4e377381c0db61130dd2e0703798e4b3679245b04817011c5c6e0701189cce0701149d0e0701149d6e0701109dce0701109e0e07010c9e6e07010c9eae07010c9f0e0701109f4e0701109fae0701109fee070114a04e070118a08e07011ca0ce070120a10e070124a16e070128a1ae07012ca1ee070134a22e07013ca26e070140a2ae070148a2ee070150a30e07015ca32e070164a34e070170a34e07017ca34e070188a34e070194a34e0701a0a34e0701aca32e0701bca30e0701c8a2ce0701d8a28e0701e8a22e0701f8a1ee07020ca18e07021ca10e070230a793282b81c0913a14ae04e070258e8d277f381c09b3a448df6e070284e95207bb81c0a83a6475e6e0702bce9b1877b81c0b73a744dd8e0702fce9f0d73b81c0cb3a84146a0fe1a83dc6a0f11a7bb069ee71a739069ce01a6b81c0de2a6b81c0dc2a6381c0d92a5b81c0d72a5381c0d62a4b81c0d42a4381c0d22a3b81c0d02a3381c0cf2a2381c0ce2a1b81c0cc2a1381c0cb2a0381c0ca29fb81c0c929eb81c0c929db81c0c829cb81c0c729bb81c0c729ab81c0c7299b81c0c7298b81c0c7297381c0c7296381c0c8294b81c0c8293381c0c9292381c0ca290b81c0cb28f381c0cc28db81c0cd28c381c0cf28ab81c0d0289381c0d2287b81c0d3286381c0d5284381c0d7282b81c0d8281381c0da27f381c0db27d381c0dd27b381c0de2793805dae01743805c4e010000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨144,160,256,352,73728,81920⟩ := (cutB 304 (cutB 280 (cutA 152 b0_ok b1_ok) (cutA 152 b2_ok b3_ok)) (cutB 328 (cutA 152 b4_ok b5_ok) (cutA 152 (cutF 77824 b6_ok b7_ok) (cutF 77824 b8_ok b9_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
