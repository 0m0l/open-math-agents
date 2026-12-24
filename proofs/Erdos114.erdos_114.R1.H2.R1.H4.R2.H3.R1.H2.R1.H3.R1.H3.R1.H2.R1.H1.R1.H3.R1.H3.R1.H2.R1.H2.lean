import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
def b0 : Box := ⟨160,168,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14067 :=
  Segment.checked (readColumns 128 0x22ce0702f8a2ce0702eca2ce0702e0a2ce0702d4a2ae0702c8a2ae0702c0a2ae0702b4a28e0702aca28e0702a0a26e070298a26e070290a24e070284a22e07027ca22e070274a20e07026ca1ee070264a1ce070260a18e070258a16e070254a12e07024ca0ee070248a0ce070244a08e070240a04e07023ca00e0702389fce0702349f8e0702309f2e0702309ece07022c9e8e07022c9e2e07022c9dce07022c9d6e07022c9d0e07022c9cae0702309c4e0702309bc8d16d2345aa8e166a3c58a9015f2445cce05aa509ece070369509b380381c0d6284381c0d4287b81c0d128ab81c0cf28db81c0cd290381c0cb292b81c0c9294b81c0c7297381c0c6299381c0c529b381c0c429cb81c0c329eb81c0c32a0381c0c32a1b81c0c32a3381c0c32a4b81c0c32a6381c0c42a7381c0c42a8b81c0c52a9b81c0c62aab81c0c72abb81c0c82ac381c0c92ad381c0cb2adb81c0cc2ae381c0ce2ae381c0d02aeb81c0d12aeb81c0d32aeb81c0d52aeb81c0d72aeb81c0d82aeb81c0da2ae381c0dc2adb81c0de2ad3806b2e41abba06aced1aa3c86a2f71a7bf0699021a4424687114ca44a791b4f22c9408815021453c84176b81c0d64c214de4e0703491e8937b381c0cf27d381c0cd27f381c0cb280b81c0ca282381c0c8284381c0c6285b81c0c5287b81c0c3289381c0c128b381c0bf28cb81c0bd28eb81c0ba291381c0b8293381c0b5295b81c0b2298381c0af29b381c0ab29e381c0a72a0b81c0a42a3381c09f2a5b81c09b2a8381c0972aa381c0942ac381c0932ae381c0922afb81c0922b1381c0922b2b81c0922b4381c0932b5b81c0942b7381c0952b8381c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13185 :=
  Segment.checked (readColumns 128 0x250e070134a4ce07012ca48e070124a44e07011ca3ee070114a3ae07010ca34e070104a2ce0700fca26e07023d1e3e387b81c08e470f0e16e0702391c3b383381c0b75ba351a3a480b81c0b75ba351a3947db81c0cb65ad96c8c460e15e8e07035d9637375381c0de668d8da8351700d45cce0700d49d6e0700d49e0e0700d49eae0700d49f2e0700d49fae0700d8a02e0700d8a0ae0700dca10e0700dca18e0700e0a1ce0700e4a22e0700eca26e0700f0a2ae0700f8a2ee0700fca32e070104a34e07010ca38e070114a3ae07011ca3ce070124a3ce070130a3ee070138a3ee070144a3ee07014ca3ce070158a38e070164a34e070174a2ee070180a2ae070190a24e07019ca20e0701aca1ae0701bca14e0701cca10e0701dca0ae0701f0a06e070200a02e0702149fee0702289fae07023c9f6e0702509f2e0702649eee0702789eae0702909e8e0702a89e4e0702c09e0e0702d89dce0702f49d8e0703149d0e070340800000000000000000000000000000001a6ba16e2d45c0b3172381c0b1273381c0b0274b81c0b0275b81c0b0276b81c0b1277381c0b2278381c0b3278b81c0b5279381c0b7279381c0b9279381c0bc278b81c0c0277b81c0c3275b81c0c82823f9cee070334e16f671b81c0d4387bbc622e7188b81c0dd289381c0d8289b81c0d328a381c0cf28a381c0cb28ab81c0c828ab81c0c428b381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨160,168,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14095 :=
  Segment.checked (readColumns 128 0x220e070300a22e0702f4a22e0702e8a22e0702e0a22e0702d4a22e0702c8a20e0702c0a20e0702b4a20e0702aca20e0702a0a1ee070298a1ee070290a1ce070288a1ce07027ca1ae070274a18e07026ca16e070268a14e070260a10e070258a0ee070254a0ae070250a08e070248a04e070244a00e0702409fee07023c9fae0702389f6e0702349f2e0702309ece07022c9e8e07022c9e2e0702289dee0702289d8e0702289d2e0702289cce0702289c6e07022c9c08b16da2c5ac8c167a3058e8d1602385cce05ba409ece0703695894380381c0d6284381c0d3287b81c0d128b381c0ce28db81c0cb290b81c0c9293381c0c7295381c0c5297b81c0c3299b81c0c229bb81c0c129db81c0c029f381c0bf2a1381c0be2a2b81c0be2a4381c0be2a5b81c0be2a7381c0be2a8381c0bf2a9b81c0bf2aab81c0c02abb81c0c12acb81c0c22adb81c0c32ae381c0c52af381c0c72afb81c0c92afb81c0ca2b0381c0cc2b0381c0ce2b0b81c0d02b0b81c0d22b0b81c0d42b0b81c0d62b0381c0d82b0381c0da2afb81c0dc2af381c0de2aeb806b8e51ad3a46b0ee1ab3cc6a8f81a8bf869d041a5c2c68d121a04686652c175b81c0d4278b81c0d027ab81c0cd27c381c0cb27e381c0c927fb81c0c8281381c0c6282381c0c5283b81c0c4285381c0c2287381c0c1288b81c0bf28a381c0be28bb81c0bc28db81c0ba28fb81c0b8292381c0b6294b81c0b3297b81c0b129a381c0ae29d381c0ab2a0381c0a82a3381c0a52a5b81c0a22a8381c09f2aab81c09d2ac381c09b2ae381c09a2afb81c0992b1381c0992b2b81c0992b4381c0992b5b81c09a2b7381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12872 :=
  Segment.checked (readColumns 128 0x24ae070140a46e070134a42e07012ca3ee070124a3ae07011ca34e070114a30e07010ca2ae070104a22e070241203f387381c08f478f8e14e07023d1e3d382b81c0b75ba391c3b480381c0b75ba351a3a47db81c0cc662dd6e8d468e55e8e07035d9438375381c0de660dcda8371700d85cae0700d89d6e0700d89dee0700d89e8e0700d89f0e0700d89f8e0700d8a00e0700dca08e0700dca0ee0700e0a16e0700e4a1ce0700e8a22e0700eca28e0700f0a2ee0700f4a32e0700fca36e070104a38e070108a3ce070110a3ee070118a40e070124a42e07012ca44e070134a44e070140a46e070148a44e070154a42e070160a3ee070170a3ae07017ca34e070188a2ee070198a28e0701a8a22e0701b8a1ce0701c8a18e0701d8a12e0701e8a0ce0701fca06e07020ca02e0702209fee0702349f8e0702489f4e07025c9f0e0702749ece0702889e8e0702a09e4e0702bc9e0e0702d49dce0702f09d6e0703149cee07033c8000000000000000000000000000000000198c516caf05c0b9171381c0b7272b81c0b6273381c0b6274381c0b6275381c0b7275b81c0b8276381c0ba276381c0bc276381c0be276381c0c1275381c0c5274381c0c9272b81c0ce271381c0d4283bc4612e8185381c0de285b81c0da286381c0d5286b81c0d1287381c0cd287b81c0ca287b81c0c7288381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨160,168,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13948 :=
  Segment.checked (readColumns 128 0x224e0702fca24e0702f0a24e0702e4a24e0702dca24e0702d0a22e0702c4a22e0702bca22e0702b0a20e0702a8a20e0702a0a1ee070298a1ce07028ca1ae070284a1ae07027ca18e070278a16e070270a14e070268a10e070264a0ee07025ca0ae070258a06e070254a04e070250a00e07024c9fce0702489f8e0702449f4e0702409f0e07023c9eae07023c9e6e0702389e0e0702389dae0702389d4e07023c9cee07023c9c8e07023c9c4e0702409bc9016d2445aa92167a4c59094160254572971733815a9c27b381c0d9280381c0d6284b81c0d3288381c0d128b381c0cf28e381c0cd290b81c0cb293381c0ca295b81c0c8297b81c0c7299b81c0c629bb81c0c529db81c0c529fb81c0c42a1381c0c42a2b81c0c42a4381c0c42a5b81c0c52a7381c0c52a8b81c0c62a9b81c0c62aab81c0c72abb81c0c82acb81c0c92adb81c0cb2ae381c0cc2aeb81c0cd2af381c0cf2afb81c0d12afb81c0d22b0381c0d42b0381c0d52b0381c0d72b0381c0d92afb81c0db2afb81c0dc2af381c0de2aeb846b8e51adba46b2ee1abbcc6aaf81a93f469f031a6429388b2a3c453e872a0c69408529b4a1408225020053a80176b81c0d54ba04de6e070345208437bb81c0ce27db81c0cc27fb81c0ca281381c0c8283381c0c6284b81c0c5286381c0c3288381c0c1289b81c0bf28bb81c0bd28db81c0bb28fb81c0b9291b81c0b6293b81c0b4296381c0b1298b81c0ae29bb81c0ab29eb81c0a82a1381c0a42a4381c0a12a6b81c09d2a8b81c09a2ab381c0972ad381c0952af381c0942b0b81c0942b2381c0942b3b81c0942b5381c0942b6b81c0952b8381c0962b9b81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13210 :=
  Segment.checked (readColumns 128 0x250e07012ca4ce070124a48e070118a44e070110a3ee070108a3ae070100a34e0700f8a2ee07023d1e3d389b81c08e470ece1ee0702351a3a385b81c08c460e0e0ee0702d96c8c460dd202e0702d96c8b458d91f6e07032d96b65b22d163557a381c0d7650d0dd4e07037998333698cc5c032172b81c032275b81c032277b81c03227a381c03227c381c03227e381c033280381c033282381c034283b81c035285b81c036286b81c037288381c038289381c03928a381c03b28b381c03d28bb81c03e28cb81c04028d381c04228db81c04428db81c04728e381c04928e381c04b28e381c04e28db81c05128d381c05428c381c05728b381c05a28a381c05e289381c061288381c065286b81c069285b81c06d284b81c071283381c075282381c07a281381c07e280381c08327f381c08827eb81c08d27db81c09227cb81c09727c381c09d27b381c0a227ab81c0a8279b81c0ae279381c0b5278381c0bc276b81c0c4274381c0cf200000000000000000000000000000000682f05b2b61702cc5c6e0702c49cae0702c09d0e0702c09d4e0702c09d8e0702c49dae0702c89dee0702cc9e0e0702d49e0e0702dc9e2e0702e49e2e0702f09e0e0702fc9dce07030c9d4e07031c9cee070334a0ef871b81c0d43863c061ce8187381c0de287b81c0d9288381c0d4288381c0d0288b81c0cc288b81c0c9289381c0c5289381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨160,168,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13900 :=
  Segment.checked (readColumns 128 0x86b81c0c2286b81c0bf286b81c0bc286b81c0b9286b81c0b7286b81c0b4286b81c0b2286381c0af286381c0ad286381c0aa285b81c0a8285b81c0a6285381c0a4284b81c0a2284b81c0a0284381c09e283b81c09c283381c09b282381c099281b81c098280b81c096280381c09527f381c09427e381c09327db81c09227cb81c09127bb81c09027ab81c08f279381c08f278381c08e277381c08e275b81c08e274381c08e272b81c08e271381c08e26fa385b68f16ba3c5a2901652445849215da4c5cce058a589eee070364a02e070358a12e07034ca20e070340a2ee070338a3ae070330a44e070328a4ee070320a58e070318a60e070314a6ae07030ca72e070308a7ae070304a80e070304a88e070300a8ee070300a94e070300a9ae070300aa0e070300aa6e070304aaae070304aaee070308ab2e07030cab6e070310abae070314abee07031cac0e070320ac2e070328ac4e070330ac6e070334ac6e07033cac6e070344ac8e07034cac8e070354ac6e07035cac6e070360ac6e07036cac4e070374ac2e01b03886bee61aebac6b6ef1acbd06aefa1aabfc6a5051a7430695131a246c67529176381c0d4278b81c0cf27b381c0cc27cb81c0ca27eb81c0c8280381c0c6281b81c0c5283381c0c3284b81c0c2286381c0c0287b81c0bf289381c0bd28ab81c0bc28cb81c0ba28eb81c0b8290381c0b6292b81c0b4295381c0b2297b81c0af29ab81c0ad29db81c0ab2a1381c0a82a4381c0a62a6b81c0a32a9381c0a02abb81c09e2ad381c09d2af381c09c2b0b81c09b2b2381c09a2b4381c09a2b5b81c09a2b6b81c09a2b8381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12912 :=
  Segment.checked (readColumns 128 0x248e070134a44e07012ca42e070120a3ee070118a3ae070110a34e070245224238c381c09048100e2ae07023d1e3e388b81c08f478f4e1ce0702391c3b385381c0b75ba351a3a483381c0b65b2311838480b81c0b65b231183747db81c0cb65ad96c8b458d95e8e07035d9235375381c0de660d0da63416f8cc5cae0700cc9d4e0700cc9dee0700cc9e6e0700cc9eee0700cc9f6e0700cc9fee0700d0a06e0700d0a0ce0700d4a14e0700d8a1ae0700dca20e0700e0a26e0700e4a2ae0700eca2ee0700f0a32e0700f8a36e070100a38e070108a3ae070110a3ce070118a3ee070120a3ee07012ca3ee070134a3ee070140a3ee07014ca3ae070158a36e070164a32e070170a2ce070180a28e070190a22e07019ca1ee0701aca18e0701c0a14e0701d0a0ee0701e0a0ae0701f4a06e070204a02e0702189fce07022c9f8e0702409f6e0702589f2e07026c9eee0702849eae07029c9e6e0702b49e2e0702d09dee0702ec9d8e0703109d0e07033c800000000000000000000000000000000001aebc16f2e05c4e0702dc9c8e0702d89cce0702d49d0e0702d89d2e0702dc9d4e0702e09d6e0702e49d6e0702ec9d6e0702f89d6e0703049d4e0703109d0e0703249cae0703389c4e070350a06f21833a860ee0184381c0da284b81c0d6285381c0d2285381c0cf285b81c0cb286381c0c8286b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨168,176,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14051 :=
  Segment.checked (readColumns 128 0x228e070300a28e0702f4a28e0702e8a28e0702dca28e0702d0a28e0702c4a28e0702bca26e0702b0a26e0702a8a26e07029ca24e070294a24e07028ca22e070284a20e070278a1ee070270a1ee070268a1ce070260a18e07025ca16e070254a14e070250a10e070248a0ce070244a0ae070240a06e07023ca02e0702389fee0702349fae0702309f6e07022c9f0e0702289ece0702289e6e0702289e0e0702289dae0702289d4e0702289cee0702289c8e0702289c08b16f22c5b28c169a345988d16223857a8f175381c0de59a48df0e0703654c99381381c0d6284b81c0d3288381c0d028b381c0ce28e381c0cc290b81c0ca293381c0c8295b81c0c6297b81c0c5299b81c0c429bb81c0c329db81c0c229f381c0c22a1381c0c12a2b81c0c12a4381c0c12a5b81c0c22a6b81c0c22a8381c0c32a9381c0c32aa381c0c42ab381c0c52ac381c0c62ad381c0c82adb81c0c92ae381c0cb2aeb81c0cd2af381c0ce2afb81c0d02afb81c0d22afb81c0d42afb81c0d52afb81c0d72afb81c0d92af381c0db2aeb81c0dd2aeb806b6e11ad3946b2ea1abbbc6aaf41a93e46a0ff1a64146910c1a1c506791d4d23093888172381c0dd4ca20ddae070355228b379381c0d127b381c0ce27d381c0cc27eb81c0cb280b81c0c9282381c0c8283b81c0c6285381c0c4286b81c0c3288b81c0c128a381c0bf28c381c0bd28e381c0ba290381c0b8292381c0b5294b81c0b2297381c0af29a381c0ab29d381c0a729fb81c0a42a2b81c0a02a5381c09b2a7b81c0972a9b81c0942abb81c0932ad381c0922af381c0922b0b81c0922b2381c0932b3b81c0932b5381c0942b6b81c0952) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13166 :=
  Segment.checked (readColumns 128 0x252e070144a50e070138a4ce070130a48e070128a42e070120a3ee070118a38e070110a32e070108a2ce0702412040389381c08f478f8e1ce07023d1e3d385381c08e470f0e0ae0702dd6e8d468e9200e0702dd6e8d468e51f4e070359accb65ad96c8c460e19e4e07036594373743819a3726a8d85c036173381c035276381c035278381c03527ab81c03527cb81c03627eb81c036280b81c037282b81c037284381c038286381c039287b81c03a288b81c03b289b81c03d28b381c03e28c381c04028cb81c04128db81c04328e381c04528eb81c04728f381c04a28fb81c04c28fb81c04e28fb81c05128fb81c05428f381c05728eb81c05a28d381c05d28c381c06028b381c064289b81c068288381c06b286b81c06f285b81c073284381c078282b81c07c281b81c081280b81c08527fb81c08a27e381c08f27d381c09427cb81c09927bb81c09f27ab81c0a5279b81c0aa279381c0b1278381c0b7277381c0be275b81c0c7273381c0d220000000000000000000000000000000006aaf45bab8171381c0b5272381c0b4273b81c0b3274b81c0b3275b81c0b4276b81c0b5277381c0b6278381c0b7278381c0b9278b81c0bb278b81c0be278381c0c1277381c0c5275b81c0c92823edcce07033ce14f471381c0d63873b461ee3188381c0db288b81c0d6288b81c0d2289381c0ce289b81c0ca289b81c0c628a381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨168,176,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14117 :=
  Segment.checked (readColumns 128 0x87381c0c2287b81c0bf287b81c0bc287b81c0ba287b81c0b7287b81c0b4287b81c0b2287b81c0af287b81c0ac287b81c0aa287381c0a8287381c0a5286b81c0a3286b81c0a1286381c09f286381c09d285b81c09b285381c099284b81c097283b81c096283381c094282381c093281b81c092280b81c09027fb81c08f27f381c08e27e381c08d27d381c08c27c381c08b27ab81c08b279b81c08a278381c08a277381c089275b81c089274381c089272b81c089271381c08926fa285b48a16aa2859a8b162a3057c8c175b81c0de5aa3cdf0e0703655692381381c0d6285381c0d3288b81c0d028bb81c0cd28eb81c0cb291381c0c8293b81c0c6296381c0c4298381c0c229a381c0c129c381c0bf29e381c0be2a0381c0bd2a1b81c0bd2a3381c0bd2a5381c0bc2a6381c0bc2a7b81c0bd2a9381c0bd2aa381c0be2abb81c0bf2acb81c0c02adb81c0c12ae381c0c22af381c0c42afb81c0c52b0381c0c72b0b81c0c92b1381c0cb2b1381c0cd2b1b81c0cf2b1b81c0d12b1b81c0d32b1b81c0d52b1381c0d72b1381c0d92b0b81c0db2b0b81c0dd2b03806bce31aeb9c6b6ec1acbc06aef61aabec6a5011a7c1c6970e1a345467f2171b81c0dc376381c0d3278b81c0cf27a381c0cc27c381c0ca27db81c0c827f381c0c7280b81c0c6282381c0c4283381c0c3284b81c0c2286381c0c0287b81c0bf289381c0bd28b381c0bc28cb81c0ba28eb81c0b8290b81c0b6293381c0b3295b81c0b1298b81c0ae29c381c0ab29f381c0a82a2381c0a52a5381c0a22a7b81c09f2a9b81c09d2abb81c09c2ad381c09b2af381c09a2b0b81c0992b2381c0992b3b81c0992b5381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12858 :=
  Segment.checked (readColumns 128 0x24ae07014ca48e070144a44e070138a40e070130a3ce070128a38e070120a34e07024d264638bb81c09249110e28e0702452242388b81c09048100e1ae070241203f384b81c0b85c23d1e3d482381c0b75ba391c3c47fb81c0b75ba391c3b47cb81c0cf658e8de4e0703659239373b819a3826a8dc5c037173381c036275b81c036278381c03627a381c03627c381c03627e381c037280381c037282381c038283b81c038285b81c039287381c03a288b81c03b28a381c03d28bb81c03e28cb81c03f28db81c04128eb81c04328f381c045290381c047290b81c049291381c04b291381c04e291b81c050291b81c053291b81c056290b81c05928fb81c05c28eb81c05f28db81c06328c381c06628ab81c06a289381c06e287b81c072286381c076284b81c07b283381c07f282381c084280b81c08927fb81c08e27e381c09327d381c09827c381c09e27b381c0a327a381c0a9279381c0b0278381c0b6276b81c0be275381c0c6273381c0d220000000000000000000000000000000000067b1c5b4be1702ec5c6e0702e89cae0702e49cee0702e49d0e0702e89d4e0702ec9d4e0702f09d6e0702f89d6e0703009d6e07030c9d4e07031c9d0e07032c9cae0703409fafa71381c0d6382bb860ee5184381c0dd284b81c0d8285b81c0d4285b81c0d0286381c0cc286b81c0c9287381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨168,176,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13936 :=
  Segment.checked (readColumns 128 0x88b81c0c1288b81c0be288b81c0bb288b81c0b8288381c0b6288381c0b3288381c0b0288381c0ae287b81c0ac287b81c0a9287381c0a7287381c0a5286b81c0a3286381c0a0286381c09f285b81c09d285381c09b284b81c099283b81c098283381c096282381c095281381c094280b81c09327fb81c09227eb81c09127db81c09027cb81c08f27bb81c08e27ab81c08d279381c08d277b81c08d276b81c08d275381c08d273b81c08d272381c08e2702385ba8f16ca3c5a89016724458e9215fa5057095175b81c0dd55a6cdf2e070360a04e070354a14e07034ca22e070340a30e070338a3ae070330a46e070328a50e070324a58e07031ca62e070318a6ae070314a72e070310a7ae070310a80e07030ca88e07030ca8ee07030ca94e07030ca9ae07030caa0e070310aa4e070310aaae070314aaee070318ab2e07031cab6e070320abae070324abce07032cabee070330ac0e070338ac2e07033cac2e070344ac4e07034cac4e070350ac4e070358ac4e070360ac4e070364ac2e07036cac0e070374ac0e01afb886bae71ae3ac6b4f01ac3d46acfa1a9c006a1061a6431328c2a3c5138882a0c753a85299cb93a83272381c0dd4d208ddce0703512684379b81c0d027bb81c0cd27db81c0cb27f381c0c9281381c0c8282b81c0c6284381c0c4285b81c0c3287b81c0c1289381c0bf28ab81c0bd28cb81c0bb28eb81c0b9290b81c0b6292b81c0b4295381c0b1297b81c0ae29ab81c0ab29db81c0a82a0381c0a42a3381c0a12a5b81c09d2a8381c09a2aab81c0972acb81c0962aeb81c0952b0381c0942b1b81c0942b3381c0942b4b81c0942b6381c0952b7b81c0962) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13192 :=
  Segment.checked (readColumns 128 0x94b81c04e293b81c04c292b81c049291b81c047290b81c04528fb81c04328e381c09148904e32e070241203f38b381c08f478f4e24e0702391c3c387b81c08d468e8e14e0702dd6e8d468e520ce0702d96c8c460e1200e07032d96b65b231183757d381c0cf650d8de6e0703659235374381983426a0cc5c033173381c033275b81c033278381c03327a381c03327c381c03327e381c033280381c034282381c034283b81c035285b81c036286b81c037288381c038289381c03a28a381c03b28b381c03d28c381c03f28cb81c04128d381c04328db81c04528e381c04728e381c04928e381c04c28e381c04e28e381c05128db81c05428cb81c05728bb81c05b28ab81c05e289381c062288381c065287381c069285b81c06d284b81c071283b81c076282381c07a281381c07f280381c08327f381c08827eb81c08d27db81c09227cb81c09827c381c09d27b381c0a327a381c0a9279b81c0af278b81c0b6277b81c0be276381c0c6273b81c0d22000000000000000000000000000000000692f85b6b81702d45c6e0702d09cce0702cc9d0e0702cc9d4e0702cc9d8e0702d09dae0702d49dee0702dc9dee0702e49e0e0702ec9e0e0702f89dee0703049dae0703149d4e0703249cce07033ca0ef671381c0d6385bb4618e4186b81c0dc287381c0d7287381c0d3287b81c0cf288381c0cb288381c0c7288b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨168,176,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13929 :=
  Segment.checked (readColumns 128 0x85b81c0c4285b81c0c1285b81c0be285b81c0bb285b81c0b8285b81c0b6285b81c0b3285b81c0b1285b81c0ae285b81c0ac285381c0aa285381c0a7284b81c0a5284b81c0a3284381c0a1283b81c09f283b81c09d283381c09b282381c09a281b81c098281381c097280381c09627fb81c09427eb81c09327db81c09227d381c09127c381c09027b381c08f27a381c08e278b81c08e277b81c08d276b81c08d275381c08d274381c08c272b81c08d271381c08d26f2345b48e16b2385a08f164a3c5829015d2445d6e0703755e9537cb81c0d8281b81c0d5285b81c0d2289381c0d028c381c0cd28f381c0cb292381c0c9294b81c0c7296b81c0c5299381c0c429b381c0c229d381c0c129f381c0c02a1381c0bf2a2b81c0bf2a4b81c0bf2a6381c0bf2a7b81c0bf2a8b81c0bf2aa381c0bf2abb81c0c02acb81c0c12adb81c0c12aeb81c0c22afb81c0c42b0381c0c52b1381c0c72b1b81c0c92b2381c0ca2b2381c0cc2b2b81c0ce2b2b81c0d02b3381c0d22b3381c0d32b3381c0d52b2b81c0d72b2b81c0d92b2381c0db2b1b81c0de2b13806c2e41b03a06bced1ae3c86b4f71ac3f46ab021a942469d0f1a54586872171b81c0dc376381c0d2278b81c0ce27ab81c0cb27cb81c0c927e381c0c727fb81c0c5281381c0c4282b81c0c3284381c0c1285b81c0c0287381c0be288b81c0bd28a381c0bb28bb81c0ba28db81c0b828f381c0b6291381c0b4293b81c0b2296381c0af299381c0ad29cb81c0ab29fb81c0a82a3381c0a62a6381c0a32a8b81c0a02aab81c09f2acb81c09d2aeb81c09c2b0381c09b2b1b81c09b2b3b81c09a2b5381c09a2b6381c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12884 :=
  Segment.checked (readColumns 128 0x248e070144a46e070138a44e070130a40e0702552a4938f381c0944a11ce38e07024d264538d381c0924910ce2ee070245224138a381c090480fce22e07023d1e3e386b81c08e470f0e12e0702dd6e8e470ed20ae0702dd6e8d468e5200e07032d96b65b231183857d381c0d1640dcde4e0703659036373b81983526a0d05c034172b81c034275381c033277b81c033279b81c03327bb81c03427db81c03427fb81c034281b81c035283381c036284b81c036286b81c037288381c038289b81c03a28ab81c03b28c381c03d28cb81c03e28db81c04028e381c04228f381c04428fb81c04628fb81c049290381c04b290381c04e290381c05028fb81c05328eb81c05628db81c05a28cb81c05d28bb81c06128a381c064289381c068287b81c06c286381c070285381c074283b81c079282b81c07d281b81c082280381c08727f381c08c27e381c09127d381c09627c381c09c27b381c0a227ab81c0a8279b81c0ae278b81c0b5277381c0bd275b81c0c6273381c0d220000000000000000000000000000000000006c2fc5bebb171381c0b9272381c0b9273381c0b9274381c0b9274b81c0ba275381c0bc275381c0be275b81c0c0275381c0c3274b81c0c6273b81c0ca272381c0cf271381c0d62813bc608e7182b81c0de283381c0d9283b81c0d5284381c0d1284b81c0cd285381c0ca285b81c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨160,168,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13839 :=
  Segment.checked (readColumns 128 0x21ee070300a1ee0702f4a1ce0702eca1ce0702e0a1ce0702d8a1ce0702cca1ae0702c4a1ae0702b8a18e0702b0a18e0702a8a16e0702a0a14e070298a12e070290a12e070288a10e070280a0ee070278a0ae070274a08e07026ca04e070268a02e0702649fee0702609fae0702589f8e0702589f4e0702549f0e0702509ece07024c9e8e0702489e2e0702489dee0702489d8e0702489d2e0702489cce0702489c8e07024c9c09316ea505b29516aa585a097164a605849a15ca74560a01733805eee070364a02e070358a12e07034ca22e070344a2ee07033ca3ae070334a44e07032ca50e070328a58e070324a62e070320a6ae07031ca72e070318a7ae070318a82e070318a88e070318a8ee070318a96e070318a9ae070318aa0e07031caa6e07031caaae070320ab0e070324ab4e070328ab8e07032cabae070330abee070334ac0e070338ac2e070340ac4e070344ac4e07034cac4e070350ac6e070358ac6e070360ac6e070364ac4e07036cac4e070374ac2e01b03886bee61af3a86b8ef1ad3d06b0f91ab3f9368a2a9c113c862a7c2940832a5c4942812a2c69427f29ec95427e2501f053a7c177381c0d54b9f4de8e070341207f37c381c0cd27e381c0cb280381c0c8282381c0c7283b81c0c5285381c0c3287381c0c1288b81c0bf28ab81c0be28c381c0bc28e381c0ba290381c0b7292381c0b5294381c0b3296b81c0b0299381c0ad29c381c0aa29f381c0a82a1b81c0a52a4b81c0a22a7381c09f2a9b81c09c2ac381c0992ae381c0972b0381c0962b1b81c0962b3381c0952b4b81c0952b6b81c0952b7b81c0962b9381c0962bab81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13256 :=
  Segment.checked (readColumns 128 0x93b81c048292b81c046292381c044290b81c04228fb81c04028e381c08f478f8e34e0702391c3c38bb81c08d468e8e26e0702311838387b81c08c460dce16e0702d96c8b458d520ee0702d56a8a450d1204e0702d56a8a450cd1f8e07032d96b55aa25123257a381c0d7640c4dd4e07037996303690c05be2f172b81c02f275381c02f277b81c02f279b81c02f27bb81c02f27db81c03027fb81c030281b81c031283381c032285381c033286381c034287b81c035288b81c037289b81c03828a381c03a28b381c03c28bb81c03d28c381c03f28cb81c04228cb81c04428cb81c04628cb81c04928cb81c04b28c381c04e28bb81c05128b381c05428a381c058289381c05b288381c05f286b81c063285b81c066284b81c06a283b81c06f282b81c073282381c078281381c07c280381c08127fb81c08627eb81c08b27e381c09027d381c09627cb81c09b27c381c0a127b381c0a727ab81c0ad279b81c0b4278b81c0bb277381c0c4274b81c0ce20000000000000000000000000000000065af85aeb616f2cc5c4e0702c49cae0702c09cee0702bc9d2e0702bc9d6e0702c09d8e0702c49dce0702c89dee0702d09dee0702d89e0e0702e09e0e0702ec9dce0702fc9dae07030c9d4e07031c9cce070330a02fd71381c0d3384bc4616e9185b81c0de286381c0d9286381c0d5286b81c0d1286b81c0cd287381c0ca287381c0c6287b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨160,168,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13703 :=
  Segment.checked (readColumns 128 0x84b81c0c3284b81c0c0284b81c0be284b81c0bb284b81c0b9284b81c0b6284381c0b4284381c0b1284381c0af283b81c0ad283b81c0ab283381c0a8283381c0a6282b81c0a4282381c0a2282381c0a1281b81c09f280b81c09d280381c09c27fb81c09b27eb81c09927e381c09827d381c09727c381c09627b381c09527ab81c094279b81c093278b81c093277381c092276381c092275381c091273b81c091272381c092271381c09226f2485b69316ba505a4941662545889715e26056a9a1733805eee070364a04e070354a14e07034ca22e070340a30e070338a3ce070330a46e070328a52e070320a5ae07031ca64e070318a6ce070314a74e070310a7ce07030ca84e070308a8ce070308a92e070308a98e070308a9ee070308aa4e070308aaae070308aaee07030cab4e070310ab8e070310abce070314ac0e070318ac2e070320ac4e070324ac8e07032cac8e070334acae070338acce070340acce070348acce070350acce070354acce07035cacce070364acae07036cacae070374ac8e01b1b8c6c4e81b03b06bcf11ae3d86b4fb1ac4046ab071a8c3469b141a447067f28176381c0d3279381c0ce27bb81c0cb27db81c0c827f381c0c6280b81c0c5282381c0c3283b81c0c1285381c0c0286b81c0be288381c0bd28a381c0bb28bb81c0ba28d381c0b828f381c0b6291381c0b4293381c0b2295b81c0b0298381c0ae29b381c0ac29eb81c0aa2a1b81c0a82a4b81c0a52a7b81c0a32aa381c0a12acb81c09f2ae381c09e2b0381c09d2b1b81c09c2b3b81c09b2b5381c09b2b6b81c09b2b8381c09b2b9b81c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12956 :=
  Segment.checked (readColumns 128 0x91b81c04b291381c048290381c09349918e3ce070249244438e381c09148904e34e070241203f38c381c08f478f8e2ae0702391c3c389381c08d468e8e1ce0702311838385381c0b65b2311837483381c0b65b22d1636480b81c0cb65ad56a8a450d15f6e070339943337a381c0d8640c8dd4e07037996323690c45bc30172381c030274b81c030277381c030279b81c03027bb81c03027db81c03027f381c031281381c031282b81c032284b81c033286381c034287b81c035289381c03628a381c03828b381c03928c381c03b28cb81c03d28d381c03f28db81c04128e381c04328e381c04628eb81c04828eb81c04b28e381c04d28db81c05028d381c05328c381c05728b381c05a28a381c05e288b81c061287b81c065286b81c069285b81c06d284381c072283381c076282381c07b281381c080280381c08427fb81c08a27eb81c08f27db81c09427cb81c09a27c381c0a027b381c0a627a381c0ac279b81c0b3278381c0ba276b81c0c3274b81c0ce2000000000000000000000000000000000006aaf05b8b81702d85c6e0702d49cae0702d49cee0702d49d0e0702d89d2e0702dc9d4e0702e49d6e0702ec9d6e0702f49d4e0703009d2e0703109cee0703209cae0703349c4e0703509fef5181bac606e0182381c0db282b81c0d7283381c0d3283b81c0d0284381c0cc284381c0c9284b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨160,168,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13720 :=
  Segment.checked (readColumns 128 0x85b81c0c2285b81c0bf285b81c0bc285381c0ba285381c0b7285381c0b5284b81c0b3284b81c0b0284381c0ae283b81c0ac283b81c0aa283381c0a8282b81c0a6282381c0a4281b81c0a3281381c0a1280b81c09f280381c09e27f381c09d27e381c09c27db81c09b27cb81c09a27bb81c09927ab81c098279b81c097278b81c097277b81c096276b81c096275381c096274381c096272b81c096271381c09726fa5c5b89816c2645a89a167a705929e160a8056ea4100733805eee070360a04e070354a14e070348a24e070340a30e070338a3ce070334a48e07032ca52e070328a5ce070324a64e070320a6ee070320a76e07031ca7ee07031ca86e07031ca8ce07031ca92e07031ca9ae07031caa0e07031caa4e070320aaae070320ab0e070324ab4e070328ab8e07032cabce070330ac0e070334ac2e070338ac4e07033cac6e070344ac8e070348acae070350acae070354acae07035cacae070360acae070368acae070370acae070374ac8e01b1b8c6c4e71b0bac6bef01aebd534882adbe93a852acbfd40822ab415427f2a9c2d447e2a7c49447c2a4c69427a2a149142792501e053878177381c0d44b1e4de8e07033d1e7b37cb81c0cc27eb81c0c9280b81c0c7282b81c0c5284381c0c3286381c0c1287b81c0c0289381c0be28b381c0bc28cb81c0ba28eb81c0b8290b81c0b6292b81c0b4294b81c0b1297381c0af299b81c0ac29cb81c0a929fb81c0a72a2b81c0a42a5381c0a22a8381c09f2aab81c09d2ad381c09a2af381c0992b1381c0982b2b81c0972b4381c0972b6381c0962b7b81c0962b9381c0972bab81c0972bbb81c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13282 :=
  Segment.checked (readColumns 128 0x93b81c046292b81c044291b81c09148904e42e070241203f38fb81c08f478f4e38e0702391c3b38cb81c08d468e4e2ce0702311837389b81c08b458d8e1ee0702291434385b81c0b55aa291433483b81c0b55aa251232481381c0ca652d16888440c15f8e070339922f37ab81c0d7638b8dd6e070379942e3690b45bc2d172381c02c274b81c02c277381c02c279381c02c27bb81c02d27db81c02d27f381c02e281381c02e282b81c02f284b81c030285b81c031286b81c032287b81c034288b81c035289b81c03728a381c03928ab81c03b28b381c03d28bb81c03f28bb81c04128bb81c04428bb81c04628b381c04928b381c04c28ab81c04f289b81c052288b81c055287b81c059287381c05c286381c060285381c064284381c068283b81c06d282b81c071281b81c075281381c07a280381c07f27fb81c08427f381c08927e381c08f27db81c09427d381c09a27cb81c0a027c381c0a627b381c0ac27a381c0b3279381c0ba277b81c0c3275381c0ce20000000000000000000000000000000006a2dc5b8b31702c45c8e0702c09cce0702bc9d0e0702bc9d4e0702c09d8e0702c49dae0702c89dce0702d09dee0702d89dee0702e09dee0702ec9dce0702f89d8e0703089d2e07031c9cce0703309c4e07034ca0af3183ba8610e0184b81c0da284b81c0d6285381c0d2285381c0ce285b81c0cb285b81c0c8285b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨160,168,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13487 :=
  Segment.checked (readColumns 128 0x20ae070314a0ae070308a0ae070300a0ae0702f4a0ae0702eca0ae0702e0a08e0702d8a08e0702d0a08e0702c4a06e0702bca06e0702b4a04e0702aca02e0702a4a02e07029ca00e0702949fee07028c9fce0702889fae0702809f8e07027c9f4e0702789f2e0702749eee07026c9eae0702689e8e0702649e4e0702649e0e0702609dce07025c9d8e0702589d4e0702589d0e0702589cae0702589c6e0702589c09616ea585b29716aa605a29916626858a9c15e278566a210733805f0e070360a04e070354a16e070348a24e070340a32e070338a3ee070330a4ae070328a54e070324a5ee070320a68e070318a70e070314a78e070314a80e070310a88e070310a90e07030ca96e07030ca9ce07030caa2e07030caa8e07030caaee070310ab2e070310ab8e070314abce070318ac0e07031cac4e070320ac8e070324acae07032cacce070330acee070338ad0e07033cad0e070344ad2e070348ad2e070350ad2e070358ad2e070360ad2e070368ad0e070370ad0e070378acee01b33946c8e91b1bb46c2f21afbdc6bafc1adc086b1081aa4386a1151a5c7068728176b81c0d3279b81c0cd27c381c0ca27e381c0c727fb81c0c5281381c0c3283381c0c1284b81c0c0286381c0be287b81c0bd289381c0bb28ab81c0ba28c381c0b828e381c0b628fb81c0b4291b81c0b3293b81c0b1296381c0af299381c0ad29bb81c0ab29f381c0a92a2381c0a72a5b81c0a52a8b81c0a32ab381c0a12adb81c09f2af381c09e2b1381c09d2b3381c09d2b4b81c09c2b6381c09c2b7b81c09c2b9381c09c2bab81c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13002 :=
  Segment.checked (readColumns 128 0x246e070120a42e07024d2646390381c0924910ce3ce070245224138e381c090480fce34e07023d1e3d38bb81c08e470ece2ae0702351a39389381c08c460dce1ce0702d96c8b458d9214e0702d56a8a450d120ce0702d56a8a450cd202e07032d96b55aa25123257db81c0d0638c4de8e0703618e30375381c0de650bcda42e16e8b85c8e0700b49d2e0700b49dae0700b49e4e0700b49ece0700b49f4e0700b89fce0700b8a02e0700bca0ae0700bca10e0700c0a16e0700c4a1ce0700c8a22e0700d0a26e0700d4a2ae0700dca2ce0700e0a2ee0700e8a30e0700f0a32e0700f8a34e070104a34e07010ca34e070114a34e070120a34e07012ca32e070138a2ee070144a2ae070150a26e070160a22e07016ca1ee07017ca1ae07018ca16e07019ca12e0701aca10e0701c0a0ce0701d0a08e0701e4a04e0701f8a02e07020c9fee0702209fae0702349f8e07024c9f4e0702609f2e0702789eee0702909ece0702ac9e8e0702c89e4e0702e49dce0703089d2e070338800000000000000000000000000000000001a4bd16dae05c0b6171b81c0b5272b81c0b4273381c0b5274381c0b5274b81c0b7275381c0b8275381c0ba275381c0bd275381c0c0274b81c0c4273b81c0c8272b81c0cd271381c0d4207fbb4600e1180b81c0dc281381c0d8281b81c0d5282381c0d1282381c0ce282b81c0cb282b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨168,176,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13838 :=
  Segment.checked (readColumns 128 0x21ae070308a1ae0702fca1ae0702f0a1ae0702e8a1ae0702dca1ae0702d4a18e0702c8a18e0702c0a16e0702b4a16e0702aca14e0702a4a14e07029ca12e070294a10e07028ca0ee070284a0ee07027ca0ce070274a08e070270a06e070268a02e070264a00e0702609fce07025c9f8e0702549f6e0702509f2e0702509eee07024c9eae0702489e6e0702449e2e0702449dce0702449d6e0702449d2e0702449cce0702449c6e0702449c09216ea485b29316a25059e9516425c5809815c26855e9e175b81c0dd27cb81c0d8281b81c0d5285b81c0d2289381c0d028cb81c0ce28fb81c0cc292381c0cb294b81c0c9297381c0c8299381c0c729bb81c0c629db81c0c529fb81c0c52a1381c0c52a3381c0c42a4b81c0c42a6381c0c52a7b81c0c52a9381c0c52aa381c0c62abb81c0c72acb81c0c72adb81c0c82aeb81c0c92afb81c0ca2b0381c0cc2b1381c0cd2b1b81c0cf2b1b81c0d02b2381c0d22b2381c0d32b2b81c0d52b2b81c0d72b2b81c0d82b2381c0da2b2381c0dc2b1b81c0de2b1b806c4e41b03a06beec1aebc46b6f61acbec6ad014ca28aa7074e218aa10d4ea0ca97144f204a8b1d4f1fca79294f1f89c8e070371347e377b81c0d34a1fcde8e07033d168337c381c0cc27e381c0ca280381c0c8281b81c0c6283381c0c4285381c0c3286b81c0c1288381c0bf289b81c0bd28bb81c0bb28d381c0b928f381c0b7291381c0b5293381c0b2295b81c0b0298381c0ad29b381c0aa29e381c0a72a0b81c0a42a3b81c0a22a6b81c09f2a9381c09c2abb81c0992adb81c0972afb81c0962b1381c0962b2b81c0952b4b81c0952b6381c0952b7b81c0962b8b81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13227 :=
  Segment.checked (readColumns 128 0x94381c04c293b81c049292b81c047291b81c045290b81c09148908e3ce070241204038e381c08f478f8e32e07023d1e3d38b381c08e470ece24e0702351a39387b81c08c460e0e14e0702d96c8b458d920ce0702d96c8b458d5202e07032d96b55aa29143457d381c0d1638ccde6e0703659032374381983126a0c45c030172b81c030275381c030277b81c030279b81c03027bb81c03027db81c03027fb81c031281b81c032283381c032285381c033286381c034287b81c036288b81c037289b81c03928ab81c03a28b381c03c28bb81c03e28c381c04028cb81c04228d381c04428d381c04728d381c04928d381c04c28cb81c04f28c381c05228b381c05528a381c058289381c05c288381c05f287381c063286381c067285381c06b284381c06f283381c073282381c078281381c07d280381c08127f381c08627eb81c08c27db81c09127d381c09627c381c09c27bb81c0a227b381c0a827a381c0ae279381c0b5278381c0bd276b81c0c5273b81c0d1200000000000000000000000000000000066b005b0b916fad85c6e0702d09cae0702cc9cee0702cc9d2e0702cc9d6e0702d09d8e0702d49dce0702d89dce0702e09dee0702ec9dee0702f49dce0703009d8e0703109d2e0703249cae070338a04f971381c0d63843bc612e6185381c0dd285381c0d8285b81c0d4286381c0d0286381c0cc286b81c0c9286b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨168,176,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13721 :=
  Segment.checked (readColumns 128 0x20ee070314a0ee070308a0ee0702fca0ee0702f4a0ee0702e8a0ee0702e0a0ee0702d4a0ee0702cca0ee0702c0a0ce0702b8a0ce0702b0a0ce0702a8a0ae0702a0a0ae070294a08e07028ca06e070288a04e070280a02e070278a00e0702709fee07026c9fae0702689f8e0702609f4e07025c9f2e0702589eee0702549eae0702509e8e07024c9e4e0702489e0e0702489dae0702449d6e0702449d2e0702409cce0702409c8e0702409c09116f2445b49116b2485a2931652505869515da5856898175b81c0dd27d381c0d8282381c0d5286381c0d2289b81c0cf28cb81c0cd28fb81c0cb292b81c0c9295381c0c8297b81c0c6299b81c0c529c381c0c429e381c0c32a0381c0c22a2381c0c12a3b81c0c12a5381c0c02a7381c0c02a8b81c0c02aa381c0c12ab381c0c12acb81c0c22adb81c0c22aeb81c0c32afb81c0c42b0b81c0c52b1b81c0c72b2381c0c82b2b81c0ca2b3381c0cb2b3b81c0cd2b4381c0cf2b4381c0d12b4381c0d22b4381c0d42b4381c0d62b4381c0d82b4381c0da2b3b81c0dc2b3381c0de2b2b846c8e51b1ba86c2ef1afbcc6baf91adbf86b1041aac286a5101a6c5c68f2271b81c0dc376b81c0d2279381c0cd27b381c0ca27d381c0c827f381c0c6280b81c0c4282381c0c2283b81c0c1285381c0bf286381c0be287b81c0bc289381c0bb28ab81c0b928cb81c0b828e381c0b6290381c0b4292381c0b2294381c0b0296b81c0ae299b81c0ac29d381c0aa2a0381c0a72a3b81c0a52a6b81c0a32a9b81c0a12abb81c09f2adb81c09e2afb81c09d2b1381c09c2b3381c09c2b4b81c09b2b6381c09b2b7b81c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 12939 :=
  Segment.checked (readColumns 128 0x92381c04e291b81c04c290b81c0954a924e40e070251284738f381c09349914e38e070245224238cb81c09048100e2ee07023d1e3e38a381c08f478f4e22e0702391c3b386b81c0b75ba351a39484b81c0b65b2311838482b81c0b65b22d1636480381c0cb65ad96c8b458d55f4e0703498c34379381c0d9638ccdd0e0658c89a8321700c45cae0700c49d4e0700c49dce0700c49e6e0700c49eee0700c49f4e0700c49fce0700c8a04e0700c8a0ae0700cca10e0700d0a18e0700d4a1ce0700d8a22e0700dca28e0700e0a2ce0700e8a30e0700f0a32e0700f4a36e0700fca38e070108a38e070110a3ae070118a3ae070124a3ae07012ca3ae070138a38e070144a34e070150a30e07015ca2ce07016ca28e070178a24e070188a1ee070198a1ae0701a8a16e0701b8a12e0701c8a0ce0701dca08e0701eca04e070200a00e0702149fce0702289fae07023c9f6e0702549f2e07026c9eee0702809ece07029c9e8e0702b49e4e0702d09e0e0702f09d8e0703149cee0703448000000000000000000000000000000000001acbf16f2ec5c4e0702e49c8e0702e09cce0702e09cee0702e49d0e0702e89d2e0702ec9d4e0702f49d4e0702fc9d2e0703089d0e0703189cee0703289c8e07033c9c0d617fbc4602e9181381c0de281b81c0da282381c0d6282b81c0d2283381c0cf283381c0cb283b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨168,176,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13721 :=
  Segment.checked (readColumns 128 0x85381c0c3285381c0c1285381c0be284b81c0bb284b81c0b9284b81c0b6284381c0b4284381c0b2283b81c0af283b81c0ad283381c0ab283381c0a9282b81c0a7282381c0a5281b81c0a3281381c0a2280b81c0a0280381c09e27fb81c09d27eb81c09c27e381c09b27d381c09a27c381c09927b381c09827a381c097279381c096278381c095277381c095276381c094275381c094273b81c094272381c095271381c09526fa585b69616ba5c5a6981672685909c160a7856ea110075b81c0dd27d381c0d7282381c0d4286381c0d2289b81c0d028d381c0ce290381c0cc292b81c0cb295b81c0c9297b81c0c829a381c0c829c381c0c729e381c0c62a0381c0c62a2381c0c62a4381c0c62a5b81c0c62a7381c0c62a8b81c0c62aa381c0c72abb81c0c72acb81c0c82adb81c0c92af381c0c92b0381c0ca2b0b81c0cb2b1b81c0cd2b2381c0ce2b2b81c0d02b3381c0d12b3b81c0d22b3b81c0d42b3b81c0d62b4381c0d72b3b81c0d92b3b81c0db2b3b81c0dc2b3381c0de2b33846cae51b1ba46c4ed1b03c86bcf74ca20ab8fc4e210ab5024f204aaf074f9fcaa70e4f9f4a9f154f9f0a951d4f9e8a85284f1e49c8e0703713479377b81c0d34a1ecdeae070339187e37cb81c0cb27eb81c0c9280b81c0c6282381c0c5284381c0c3285b81c0c1287381c0bf288b81c0bd28ab81c0bb28c381c0ba28db81c0b828fb81c0b5291b81c0b3293b81c0b1296381c0af298b81c0ac29bb81c0a929eb81c0a72a1b81c0a42a4b81c0a22a7381c09f2aa381c09c2acb81c09a2aeb81c0992b0381c0982b2381c0972b3b81c0972b5b81c0962b7381c0962b8b81c0972ba381c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13273 :=
  Segment.checked (readColumns 128 0x250e070128a4ce07011ca48e07024d2645391b81c09148908e40e070241204038f381c08f478f8e38e0702391c3c38cb81c08d468e8e2ce0702311838389381c08c460dce1ee0702d96c8b458d5216e0702d56a8a450d120ce0702d56a89448c9202e07032d96b55aa25123157db81c0d2630c0de6e0703658e2f374381962e2698b85be2d172b81c02d275381c02d277381c02d279b81c02d27bb81c02d27d381c02e27f381c02e281381c02f282b81c030284b81c030285b81c032287381c033288381c034289381c036289b81c03728a381c03928b381c03b28b381c03d28bb81c03f28bb81c04228c381c04428bb81c04728bb81c04928b381c04c28ab81c04f289b81c052289381c056288381c059287381c05d286381c061285381c065284381c069283b81c06d282b81c071281b81c076281381c07b280381c08027fb81c08527eb81c08a27e381c08f27db81c09527d381c09a27c381c0a027bb81c0a627ab81c0ad27a381c0b4278b81c0bc277381c0c5274381c0d1200000000000000000000000000000000006b2e45bab6171381c0b4272381c0b3273b81c0b2274b81c0b3275381c0b3276381c0b4276b81c0b6277381c0b8277381c0ba277381c0bd276b81c0c0275b81c0c4274381c0c8272b81c0ce271381c0d5282bc060ce7183b81c0de283b81c0d9284381c0d5284b81c0d1284b81c0cd285381c0ca285381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨168,176,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13511 :=
  Segment.checked (readColumns 128 0x208e070318a08e070310a08e070304a08e0702fca06e0702f0a06e0702e8a06e0702dca06e0702d4a06e0702cca04e0702c0a04e0702b8a02e0702b0a02e0702a8a00e0702a0a00e0702989fee0702909fce07028c9fae0702849f8e07027c9f4e0702789f2e0702749f0e0702709ece07026c9e8e0702689e6e0702649e2e0702609dee07025c9dae0702589d6e0702549d2e0702549cee0702549c8e0702549c4e0702509be9516e2545b29616aa585a0971652645869a15da705649f1075b81c0dd27d381c0d7282381c0d4286b81c0d128a381c0cf28db81c0cd290b81c0cb293381c0ca295b81c0c8298381c0c729ab81c0c629cb81c0c429f381c0c42a1381c0c32a2b81c0c22a4b81c0c22a6381c0c22a8381c0c22a9b81c0c22ab381c0c22ac381c0c32adb81c0c32aeb81c0c42b0381c0c52b1381c0c52b2381c0c62b2b81c0c82b3b81c0c92b4381c0cb2b4b81c0cc2b4b81c0ce2b5381c0d02b5b81c0d12b5b81c0d32b5b81c0d52b5b81c0d72b5b81c0d92b5381c0db2b5381c0dd2b4b806d0e31b3b9c6cceb1b23c06c4f51b03e86bcff1adc146b10b1aac446a3181a5c89c8e07036ce7d3377381c0d1379b81c0cc27bb81c0c927db81c0c627fb81c0c4281381c0c2282b81c0c1284381c0bf285b81c0be287381c0bc288b81c0bb28a381c0b928bb81c0b728d381c0b628eb81c0b4290b81c0b2292b81c0b0294b81c0ae297381c0ac29a381c0aa29d381c0a92a0b81c0a72a4381c0a52a7b81c0a32aa381c0a12acb81c09f2aeb81c09e2b0b81c09d2b2381c09d2b4381c09c2b5b81c09c2b7381c09c2b8b81c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12988 :=
  Segment.checked (readColumns 128 0x246e0702592c4c391381c0954a924e42e070251284738fb81c09249110e3ce070245224238e381c09048100e32e07023d1e3e38bb81c08e470f0e28e0702351a3a388b81c08c460e0e1ae0702d96c8c460dd212e0702d96c8b458d520ae07032d96b55aa291434580381c0cb65ad56a8a450cd5f4e07034d8831379b81c0d9630c0dd0e0658c09a62f16f8b85c8e0700b89d2e0700b89dce0700b89e4e0700b89ece0700b89f4e0700b89fae0700bca02e0700bca08e0700c0a0ee0700c4a14e0700c8a1ae0700cca20e0700d0a26e0700d8a2ae0700dca2ce0700e4a30e0700eca32e0700f4a34e0700fca34e070104a36e070110a36e070118a34e070124a34e07012ca32e070138a2ee070148a2ae070154a26e070160a24e070170a1ee070180a1ae070190a16e0701a0a12e0701b0a10e0701c0a0ce0701d4a08e0701e4a04e0701f8a00e07020c9fee0702209fae0702389f8e07024c9f4e0702649f0e07027c9eee0702949eae0702b09e6e0702cc9e2e0702ec9dae0703109cee0703448000000000000000000000000000000000001a8bf16e2ec5c0b9171b81c0b8272b81c0b8273b81c0b8274381c0b9274b81c0bb274b81c0bd274b81c0bf274b81c0c2274381c0c5273381c0ca272381c0cf2703585f2f517f3ac5fee0180381c0db280b81c0d7281381c0d3281381c0d0281b81c0cd282381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨160,176,192,224,77824,98304⟩ := (cutF 88064 (cutA 168 (cutF 82944 (cutB 208 b0_ok b1_ok) (cutB 208 b2_ok b3_ok)) (cutF 82944 (cutB 208 b4_ok b5_ok) (cutB 208 b6_ok b7_ok))) (cutA 168 (cutF 93184 (cutB 208 b8_ok b9_ok) (cutB 208 b10_ok b11_ok)) (cutF 93184 (cutB 208 b12_ok b13_ok) (cutB 208 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
