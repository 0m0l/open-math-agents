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
def b0 : Box := ⟨160,168,224,240,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14245 :=
  Segment.checked (readColumns 128 0x210e070310a10e070304a10e0702fca10e0702f0a12e0702e4a12e0702dca12e0702d0a12e0702c8a12e0702bca10e0702b4a10e0702a8a10e0702a0a10e070298a0ee070290a0ee070288a0ce070280a0ae070278a08e070270a06e070268a04e070264a02e07025c9fee0702589fce0702509f8e07024c9f4e0702489f2e0702449eee0702409eae07023c9e6e0702389e2e0702349dce0702349d8e0702309d4e0702309cee0702309c8e07022c9c08b16f22c5b48c16aa3059c8c16323457e8d1733816e8f27bb81c0d956a48e02e0703594498385381c0d3288b81c0d028bb81c0cd28eb81c0ca291b81c0c8294381c0c5296b81c0c3298b81c0c129b381c0bf29d381c0be29f381c0bc2a0b81c0bb2a2b81c0bb2a4381c0ba2a5b81c0ba2a7381c0ba2a8b81c0ba2aa381c0ba2ab381c0bb2acb81c0bc2adb81c0bc2aeb81c0bd2afb81c0bf2b0b81c0c02b1381c0c22b1b81c0c42b2381c0c62b2b81c0c82b3381c0ca2b3381c0cc2b3381c0ce2b3b81c0d02b3b81c0d22b3b81c0d42b3381c0d62b3381c0d92b2b81c0db2b2381c0dd2b1b806c4e31b0ba06beec1aebc46b6f61acbf06af011aa41c6a10d1a645868b2175b81c0d2378381c0cd27a381c0c927bb81c0c727db81c0c527f381c0c3280b81c0c2282381c0c0283381c0bf284b81c0be286381c0bd287b81c0bc289381c0bb28ab81c0b928c381c0b828db81c0b728fb81c0b5292381c0b3294b81c0b1297381c0b029ab81c0ae29e381c0ac2a1b81c0aa2a4b81c0a82a7b81c0a52aa381c0a42abb81c0a22adb81c0a12af381c0a02b1381c09f2b2b81c09f2b4381c09e2b5b81c09e2b6b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12998 :=
  Segment.checked (readColumns 128 0x90b81c05028fb81c04d28f381c04b28e381c0954a924e34e070251284738c381c09349914e2ce0702492443389b81c09148904e20e070241203f386b81c08f478f4e12e0702dd6e8e470f120ae0702dd6e8e470ed200e0702dd6e8d468e51f4e070359accb65ad96c8c460e19e8e0703619237375381c0de660d8da63616f8d45cae0700d49d4e0700d09dce0700d09e6e0700d09eee0700d09f6e0700d49fee0700d4a04e0700d4a0ce0700d8a12e0700dca18e0700e0a1ee0700e4a24e0700e8a2ae0700eca30e0700f4a36e0700f8a3ae070100a3ee070108a42e070110a44e070118a46e070120a48e07012ca4ae070134a4ae070140a4ae07014ca48e070158a44e070164a40e070170a3ce07017ca36e07018ca30e07019ca2ae0701aca24e0701bca1ee0701cca18e0701dca12e0701f0a0ce070200a08e070214a02e0702289fee07023c9f8e0702509f4e0702689f0e0702809ece0702989e8e0702b09e2e0702cc9dee0702e89d8e07030c9cee070338a5b1a19745065b10195c346550a19442064d07191c186430518f4146370618bc2040000000000000000000000001a8c316eaf85c0bc171b81c0bb272381c0bb272b81c0bc273381c0bd273b81c0be273b81c0c0273b81c0c3273b81c0c6272b81c0ca272381c0cf271381c0d5207f3b05fee1180381c0dc281381c0d8281b81c0d5282381c0d1282b81c0ce283381c0ca283b81c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨160,168,224,240,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14080 :=
  Segment.checked (readColumns 128 0x82b81c0c6282b81c0c3282b81c0c0282b81c0be282b81c0bb282b81c0b8282b81c0b6282b81c0b3282b81c0b1282b81c0af282b81c0ac282381c0aa282381c0a8282381c0a6281b81c0a4281b81c0a2281381c0a0280b81c09e280381c09d27f381c09b27eb81c09a27e381c09827d381c09727cb81c09627bb81c09527ab81c09327a381c092279381c092278381c091277381c090275b81c090274b81c08f273b81c08f272381c08f2702385bc8e16da3c5ac8f168a3c59490161a4457891173381669327bb81c0d953a64e04e070354a14e070348a24e070340a30e070334a3ce070328a48e070320a52e070318a5ce070310a66e070308a6ee070304a76e0702fca7ee0702f8a86e0702f4a8ce0702f4a94e0702f0a9ae0702f0aa0e0702f0aa6e0702f0aace0702f0ab0e0702f4ab6e0702f4abae0702f8abee0702fcac2e070300ac4e070308ac8e07030cacae070314acce07031cacee070324ad0e07032cad0e070334ad0e07033cad2e070344ad2e07034cad2e070354ad0e07035cad0e070364acee070370acce070378acce11b23946c6e91b0bb86c0f31af3e06b6fd1acc0c6ad091a9c3c69d171a4489d6e070348e793278381c0cc37ab81c0c927c381c0c627e381c0c427fb81c0c2281381c0c0282b81c0bf284381c0be285381c0bc286b81c0bb288381c0ba289b81c0b928b381c0b828cb81c0b628eb81c0b5290381c0b3292b81c0b2295381c0b0297b81c0ae29b381c0ad29eb81c0ab2a2b81c0a92a5b81c0a72a8b81c0a52aab81c0a42acb81c0a32aeb81c0a12b0381c0a12b2381c0a02b3b81c09f2b5381c09f2b6b81c09f2b7b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12757 :=
  Segment.checked (readColumns 128 0x240e070138a3ee0702592c4b38f381c0954a924e38e070251284738d381c09349914e30e070245224238b381c09048100e26e070241203f388381c08f478f4e1ae0702391c3b384b81c0b75ba351a3a482b81c0b65b2311838480381c0cb65ad96c8c460dd5f4e07033d923637a381c0d8640d4dd4e07037996343698cc5bc33172381c032274b81c032277381c032279381c03227b381c03227d381c03227f381c033281381c033282b81c034284381c035285b81c036287b81c037288b81c03828a381c03928bb81c03b28d381c03c28e381c03e28f381c04028fb81c042290381c044290b81c046291381c049291b81c04b291b81c04e291381c051290b81c05428fb81c05728eb81c05a28db81c05e28c381c06128ab81c065289b81c069288381c06d286b81c071285b81c075284381c07a283381c07f281b81c083280b81c08827fb81c08e27eb81c09327db81c09927cb81c09e27bb81c0a527a381c0ab279381c0b2278381c0ba276b81c0c2274381c0ce20091c6c64717190c5463d1418dc504000000000000000000000000000001a6c316e2f85c0bc171381c0bb272381c0bb272b81c0bb273381c0bc273b81c0be273b81c0c0273b81c0c3273381c0c6272b81c0ca272381c0ce271381c0d5207d3b85f8e217eb81c0dd27fb81c0d9280381c0d6280b81c0d2281381c0cf281b81c0cc282381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨160,168,240,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14246 :=
  Segment.checked (readColumns 128 0x1fee070324a00e070318a00e07030ca02e070300a02e0702f8a04e0702eca04e0702e0a04e0702d8a04e0702cca06e0702c4a06e0702b8a06e0702b0a04e0702a8a04e07029ca04e070294a04e07028ca02e070284a00e07027c9fee0702749fce0702709fae0702689f8e0702649f6e07025c9f4e0702589f0e0702509eee07024c9eae0702489e6e0702449e2e0702409dee07023c9dae0702389d6e0702389d2e0702349cce0702349c8e0702309c08c16f2305b48b16aa2c59e8b163a2c5808c173381708d27bb81c0d957a3ce04e0703594e93385381c0d2288b81c0cf28c381c0cc28f381c0c9291b81c0c6294b81c0c3297381c0c1299381c0be29bb81c0bc29db81c0ba29fb81c0b92a1381c0b72a3381c0b62a4b81c0b52a6b81c0b52a8381c0b52a9b81c0b52aab81c0b52ac381c0b52adb81c0b62aeb81c0b72afb81c0b82b0b81c0b92b1b81c0bb2b2381c0bd2b2b81c0bf2b3381c0c12b3b81c0c32b4381c0c52b4b81c0c72b4b81c0c92b5381c0cc2b5381c0ce2b5381c0d02b5381c0d22b5381c0d52b4b81c0d72b4b81c0da2b4381c0dc2b3b806cce21b239c6c6eb1b0bc06bef51aebec6b7011ac41c6ab0e1a8c5dd2e070348e992077381c0cc3a24ade4e070320deae0703149f0e0703089f6e0703009fce0702fca02e0702f4a06e0702f0a0ce0702eca12e0702e8a16e0702e4a1ce0702e0a20e0702dca26e0702dca2ce0702d8a30e0702d4a38e0702d0a40e0702cca48e0702c8a52e0702c4a60e0702bca72e0702b8a84e0702b4a92e0702aca9ee0702a8aa6e0702a4aaee0702a0ab4e07029cabce070298ac2e070294ac8e070294acee070290ad52592b81c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13416 :=
  Segment.checked (readColumns 128 0x238e070269345338db81c0984c140e34e07025d2e4e38c381c0964b130e2ee0702552a4938ab81c0944a11ce26e07024d2645388b81c0924910ce1ce0702452241385b81c0b85c2412040483b81c0b85c23d1e3e481b81c0b85c23d1e3d47fb81c0cc662dd6e8e470ed5f4e070341923a379b81c0d8640e4dd4e07037998383698dc5bc37172381c036274b81c036277381c036279381c03627b381c03627d381c03627eb81c036280b81c036282381c037284381c038285b81c039287381c039288b81c03b28a381c03c28b381c03d28cb81c03f28e381c04028f381c042290381c044291b81c046292b81c048293381c04a293b81c04d294381c04f294381c052293b81c055293381c058292b81c05b291381c05f290381c06228eb81c06628d381c06a28b381c06e289b81c072288381c076286381c07a284b81c07f283381c084281b81c089280b81c08e27f381c09327db81c09927cb81c09f27b381c0a527a381c0ab278b81c0b2277b81c0ba299499d8e070308e6d1b73b81c0ce39c4486710c19bc1c66d0319ac00668fd1993ec662f9197bdc65cf61963d4654f4194bd064ef41923d0644f41903d063af518dbd8630f718abe0622fa1863f8400000000000000001b4c51703085c0c1171381c0c1271b81c0c2271b81c0c4272381c0c6272381c0c8271b81c0cc271381c0d02703584001e8e017bb81c0dc27cb81c0d927db81c0d527e381c0d227f381c0cf27fb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨160,168,240,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14061 :=
  Segment.checked (readColumns 128 0x1f8e0703289fae0703209fae0703149fae0703089fce0703009fce0702f49fce0702e89fee0702e09fee0702d49fee0702cc9fee0702c49fee0702b89fee0702b09fee0702a89fce0702a09fce0702949fae07028c9fae0702889f8e0702809f6e0702789f4e0702749f2e07026c9eee0702689ece0702609eae07025c9e6e0702589e4e0702549e0e0702509dce07024c9d8e0702489d4e0702449d0e0702449cce0702409c6e0702409c08f16f23c5b48f16b23c5a28f165a3c5868f15ea405cce05a2449f0e0703655495381381c0d5285b81c0d2289381c0cf28cb81c0cc28fb81c0ca292b81c0c7295381c0c4297b81c0c2299b81c0c029c381c0be29e381c0bc2a0381c0bb2a2381c0b92a4381c0b82a5b81c0b82a7381c0b72a8b81c0b72aa381c0b72abb81c0b72ad381c0b72ae381c0b82afb81c0b92b0b81c0ba2b1b81c0bb2b2381c0bc2b3381c0be2b3b81c0c02b4381c0c22b4b81c0c42b5381c0c62b5b81c0c82b5b81c0ca2b6381c0cd2b6381c0cf2b6381c0d12b6381c0d32b6381c0d62b5b81c0d82b5b81c0db2b5381c0dd2b4b806d0e41b3ba06caed1b1bc86c4f71afbf06bb021adc206af101a9c65d4e070344e9d2277b81c0cb3a3cb5e6e07031cdece0703109f2e0703049f8e0702fc9fee0702f4a04e0702f0a0ae0702eca0ee0702e4a14e0702e0a1ae0702dca1ee0702dca24e0702d8a28e0702d4a2ee0702d0a34e0702cca3ae0702c8a42e0702c4a4ae0702c0a54e0702bca62e0702b8a74e0702b4a86e0702aca96e0702a8aa0e0702a4aab1a8d381c0a83acb81c0a72ae381c0a72b0381c0a62b1b81c0a52b3381c0a52b54964ae070290ed92693381c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13193 :=
  Segment.checked (readColumns 128 0x8db81c0994c944e36e07025d2e4e38d381c0964b130e30e0702552a4938bb81c0944a11ce2ae07024d2645389b81c0924910ce22e0702452241387381c090480fce16e0702e1708f478f5210e0702dd6e8e470f1208e0702dd6e8d468e91fee07033198b75ba351a3957d381c0d1638e0de6e0703618e37375381c0de658d8da43516f0d05c8e0700d09d2e0700d09dae0700cc9e2e0700cc9eae0700cc9f2e0700cc9fae0700d0a00e0700d0a08e0700d4a0ee0700d4a14e0700d8a1ae0700dca20e0700e0a24e0700e8a2ae0700eca30e0700f0a34e0700f8a3ae070100a3ee070108a42e070110a46e070118a48e070120a4ae07012ca4ce070134a4ce070140a48e07014ca46e070158a42e070164a3ee070174a38e070180a32e070190a2ee0701a0a28e0701b0a22e0701c0a1ce0701d0a16e0701e4a10e0701f8a0ae070208a06e07021ca00e0702349fce0702489f8e0702609f2e0702749eee0702909eae0702a89e4e0702c49e0e0702e49d8e070308a612374381c0cd39a45c66b1119a4306670919941466103197c0065cfe1963f4656fc194bec64efa192be8646f9190be863efa18e3e8632fb18b3f0626fe18740440000000000000000001b2c416fb085c0c1171381c0c1271b81c0c2271b81c0c3272381c0c5272381c0c8271b81c0cb271381c0d02703544001e0e217a381c0de27b381c0da27c381c0d727cb81c0d327d381c0d027db81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨168,176,224,240,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14255 :=
  Segment.checked (readColumns 128 0x20ae070318a0ce070310a0ce070304a0ce0702f8a0ce0702eca0ee0702e4a0ee0702d8a0ee0702d0a0ee0702c4a0ee0702bca0ee0702b0a0ee0702a8a0ce07029ca0ce070294a0ce07028ca0ae070284a0ae07027ca08e070274a06e07026ca04e070268a02e0702609fee07025c9fce0702549f8e0702509f6e07024c9f2e0702449f0e0702409ece07023c9e8e0702389e4e0702349e0e0702349dae0702309d6e0702309d2e07022c9cce07022c9c6e0702289c08a16ea285b08a169a2c5988b162a3057c8c175b81c0dd5aa38df4e0703615891381b81c0d550a5ce16e070348a26e07033ca32e070330a3ee070324a48e07031ca52e070310a5ce070308a66e070300a6ee0702f8a76e0702f4a7ee0702eca86e0702e8a8ce0702e4a94e0702e4a9ae0702e0aa0e0702e0aa6e0702e4aaae0702e4ab0e0702e4ab4e0702e8abae0702ecabee0702f0ac2e0702f4ac4e0702fcac6e070304acae07030cacce070310acee070318acee070320ad0e07032cad0e070334ad0e07033cad2e070344ad0e07034cad0e070354ad0e07035cacee070368acee070370acce01b2b886c6e61b13a86c0ef1af3d06b8fa1ad3fc6af051aa42c6a11371381c0db3a5c75d6e070344e872878381c0cc379b81c0c927bb81c0c627d381c0c427eb81c0c2280381c0c1281b81c0bf283381c0be284381c0bd285b81c0bc287381c0bb288381c0ba289b81c0b928b381c0b828cb81c0b628eb81c0b5290b81c0b3292b81c0b1295b81c0af298b81c0ae29cb81c0ac2a0b81c0aa2a3b81c0a82a6b81c0a62a9381c0a42ab381c0a32ad381c0a12aeb81c0a02b0381c0a02b2381c09f2b3b81c09f2b5381c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13073 :=
  Segment.checked (readColumns 128 0x90b81c054290381c0994c944e3ee070261304f38eb81c0964b130e38e0702552a4a38d381c0944a120e2ee07024d264638ab81c09249110e24e0702452242387b81c09048100e18e0702e1708f478f9210e0702e1708f478f5208e0702dd6e8e470f11fee07033198b75ba351a3a57cb81c0d2640e4de4e0703659038373b81983726a0d85c036172b81c035275381c035277381c035279b81c03527bb81c03527db81c03527f381c036281381c036282b81c037284b81c038286381c038287b81c03a289381c03b28ab81c03c28c381c03d28d381c03f28eb81c04128fb81c042290b81c044291381c046292381c049292381c04b292b81c04e293381c050292b81c053292381c056291b81c059290b81c05c28f381c06028db81c06428cb81c06728ab81c06b289381c06f287b81c073286381c078284b81c07c283381c081282381c086280b81c08b27fb81c09027e381c09527d381c09b27c381c0a027ab81c0a7279b81c0ad278b81c0b4277381c0bc275b81c0c5273381c0d1297c5865f1119743465b0a195c1c65305193c0c64b02191c086430118f4046370218bc106250710000000000000000000000006b3145bcc11702fc5c6e0702f89c8e0702fc9cae0702fc9cce0703049cce07030c9cce0703149cce0703209cae0703309c6e0703409c0d7107e3a85fae017fb81c0db280381c0d7280b81c0d4281b81c0d0282381c0cd282b81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨168,176,224,240,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14081 :=
  Segment.checked (readColumns 128 0x204e070320a06e070314a06e070308a06e0702fca06e0702f4a06e0702e8a08e0702e0a08e0702d4a08e0702cca08e0702c0a06e0702b8a06e0702b0a06e0702a4a06e07029ca04e070294a04e07028ca02e070284a00e07027c9fee0702749fce0702709fae0702689f8e0702649f4e0702609f2e0702589f0e0702549ece0702509e8e07024c9e6e0702489e2e0702449dee0702409dae07023c9d4e07023c9d0e0702389cce0702389c6e0702389c08d16ea345b28d16aa3859e8e16423c5828f15d2405d6e070375629237d381c0d852a60e08e070350a18e070344a26e07033ca34e070330a40e070328a4ae07031ca56e070314a5ee07030ca68e070304a70e070300a7ae0702f8a80e0702f4a88e0702f0a90e0702eca96e0702eca9ce0702e8aa2e0702e8aa8e0702e8aaee0702ecab4e0702ecab8e0702f0abce0702f4ac0e0702f8ac4e0702fcac8e070300acae070308acee070310ad0e070318ad2e070320ad2e070324ad4e07032cad4e070334ad6e070340ad6e070348ad6e070350ad4e070358ad4e070360ad2e070368ad2e070374ad0e01b3b8c6cae71b23b06c4f11b0bd86bcfb1ae4046b3061ab4306a51571b81c0db3a6c79d8e070344e8d2978b81c0cb37a381c0c827c381c0c527db81c0c327f381c0c1280b81c0c0282381c0be283b81c0bd285381c0bc286381c0bb287b81c0b9289381c0b828a381c0b728bb81c0b628db81c0b428f381c0b3291381c0b1293381c0b0296381c0ae299381c0ac29d381c0ab2a1381c0a92a4b81c0a72a7b81c0a52aa381c0a42ac381c0a32adb81c0a22afb81c0a12b1381c0a02b2b81c09f2b4b81c09f2b6381c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12843 :=
  Segment.checked (readColumns 128 0x90381c0994c948e3ee070261304f38f381c0974b934e3ae0702552a4a38db81c0944a120e32e07024d264638bb81c0924910ce2ae0702452241389381c09048100e1ee07023d1e3e386381c0b75ba391c3c484381c0b75ba391c3b482381c0b75ba351a3947fb81c0cb65ad96c8c460e15f2e07034d8c37379381c0d9638d8dd0e0660d49a8341700d05cae0700cc9d2e0700cc9dce0700cc9e4e0700cc9ece0700cc9f4e0700cc9fce0700cca02e0700d0a0ae0700d4a10e0700d4a16e0700d8a1ce0700dca22e0700e0a28e0700e8a2ce0700eca32e0700f4a36e0700f8a3ce070100a40e070108a42e070110a44e07011ca44e070124a46e070130a46e070138a46e070144a42e070150a3ee07015ca3ae07016ca36e070178a30e070188a2ce070194a26e0701a4a20e0701b4a1ae0701c8a16e0701d8a10e0701eca0ce0701fca06e070210a02e0702249fee0702389f8e0702509f4e0702649f0e07027c9ece0702949e8e0702b09e4e0702cc9dee0702ec9d8e0703109cce070344824f1a193c5864d121924406450e19043463b0c18d43462b0f100000000000000000000000000006ab145bac11702fc5c4e0702f89c8e0702f89cae0702fc9cce0703009cce0703089cce0703149cce0703209cae07032c9c6e0703409c0d7107c3b05f4e017e381c0dc27eb81c0d827fb81c0d5280381c0d1280b81c0ce281381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨168,176,240,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14219 :=
  Segment.checked (readColumns 128 0x1fae07032c9fae0703209fce0703149fce07030c9fee0703009fee0702f4a00e0702eca00e0702e0a00e0702d4a00e0702cca02e0702c0a02e0702b8a02e0702b0a02e0702a4a02e07029ca00e070294a00e07028ca00e0702849fee07027c9fce0702749fae07026c9f8e0702689f6e0702609f2e07025c9f0e0702549eee0702509eae07024c9e8e0702449e4e0702409e0e07023c9dce07023c9d8e0702389d4e0702349d0e0702349cae0702309c6e0702309c08b16e22c5b08b169a2859a8a162a2857e8b175b81c0dd5b230df4e0703615c8f382381c0d552a48e18e070344a26e070338a32e07032ca3ee070320a4ae070314a54e070308a5ee070300a68e0702f4a70e0702eca78e0702e4a80e0702dca88e0702d8a8ee0702d4a96e0702d0a9ce0702d0aa2e0702ccaa8e0702ccaaee0702d0ab2e0702d0ab8e0702d4abce0702d4ac0e0702d8ac4e0702e0ac8e0702e8acce0702ecacee0702f4ad0e070300ad2e070308ad4e070310ad6e070318ad6e070320ad6e070328ad8e070334ad8e07033cad8e070344ad6e070350ad6e070358ad6e070364ad4e07036cad2e070378ad0e11b3b946caea1b23bc6c4f41b03e46bcff1adc146b10d71381c0db3aac59d4e070340ea11e77381c0cb3a549de4e07031ce81347ab81c0c437bb81c0c227d381c0c027eb81c0be280381c0bc281381c0bb282b81c0ba284381c0b9285381c0b8286b81c0b7287b81c0b7289381c0b628a381c0b528bb81c0b428d381c0b328eb81c0b2290381c0b1292b81c0b0295381c0af299b81c0ae29f381c0ac2a3c4e26e0702ace9b168b381c0aa3a8c6230e0702a4eab1a8d381c0a83acb81c0a72ae381c0a62b0381c0a52b1c8642e070294ecd2391b81c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13513 :=
  Segment.checked (readColumns 128 0x8db81c09c4e15ce36e070269345438d381c0994c948e32e070261304f38c381c0974b934e2ce0702552a4a38a381c0944a120e24e07024d2646388381c09249110e1ae0702452242385381c0b95ca452241483b81c0b85c241203f481b81c0b85c23d1e3e47f381c0cc662dd6e8e470f15f0e07034d8c3b379381c0da640e8dcee0660e49a8381700e05cae0700dc9d2e0700dc9dce0700d89e4e0700d89ece0700d89f2e0700dc9fae0700dca00e0700dca08e0700e0a0ee0700e0a14e0700e4a1ae0700e8a20e0700eca26e0700f4a2ce0700f8a30e0700fca36e070104a3ae07010ca40e070114a44e07011ca48e070124a4ce07012ca50e070134a50e070140a50e07014ca50e070158a4ce070164a4ae070170a46e07017ca40e07018ca3ae070198a34e0701a8a2ce0701b8a26e0701c8a20e0701dca18e0701eca12e070200a0ce070214a06e070224a00e07023c9fce0702509f6e0702689f0e07027c9ece0702989e6e0702b09e2e0702cc9dce0702eca692275b81c0c439bc61cce070344e730f19c4286710619bc0466afe19a3ec666f9198bdc660f51973d065af3195bc8652f1193bc464af1191bc4642f118fbc8638f218cbcc62cf4189bd8620f8185bec400000000000000001b6c71703145c0c5171381c0c5271b81c0c6271b81c0c8271b81c0ca271b81c0ce271381c0d227035c4001e4e017ab81c0db27bb81c0d827cb81c0d427d381c0d127e381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨168,176,240,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 14029 :=
  Segment.checked (readColumns 128 0x7cb81c0cc27d381c0ca27d381c0c727db81c0c427db81c0c227e381c0bf27e381c0bc27e381c0ba27eb81c0b727eb81c0b527eb81c0b327eb81c0b027eb81c0ae27eb81c0ac27eb81c0a927eb81c0a727e381c0a527e381c0a327db81c0a127d381c09f27cb81c09e27c381c09c27bb81c09b27b381c09927ab81c098279b81c097279381c095278381c094277b81c093276b81c092275b81c091274b81c091273b81c090272b81c090271381c08f27023c5ba8e16ca385aa8e167a385928e1612385768f175b81c0dd59240df4e0703615294382381c0d4286b81c0d128a381c0ce28d381c0cb290381c0c9293381c0c6295b81c0c4298381c0c129ab81c0bf29cb81c0bd29eb81c0bb2a0b81c0ba2a2b81c0b82a4b81c0b72a6381c0b62a8381c0b62a9b81c0b62ab381c0b62acb81c0b62adb81c0b62af381c0b72b0381c0b72b1381c0b82b2381c0b92b3381c0bb2b3b81c0bd2b4b81c0bf2b5381c0c12b5b81c0c32b6381c0c52b6b81c0c72b6b81c0c92b6b81c0cb2b7381c0ce2b7381c0d02b7381c0d22b7381c0d52b6b81c0d72b6b81c0da2b6381c0dc2b5b806d4e21b4b986ceeb1b33c06c8f51b13ec6c1011af4186b70e71381c0db3abc5dd6e070340ea51f77b81c0ca3a6ca1e4e070318e87357b381c0c337cb81c0c127db81c0bf27f381c0bd280b81c0bb282381c0ba283b81c0b9284b81c0b8286381c0b7287381c0b6288b81c0b5289b81c0b428b381c0b328c381c0b228db81c0b128f381c0b0291381c0af293381c0ae295b81c0ad29a381c0ac29fb81c0ab2a445228e0702a8e9d178bb81c0a93a9c6632e0702a0eaf1b8db81c0a73adc763ae07029cebce070298ac52190b81c0a53b2c8a44e070294ed12492381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13279 :=
  Segment.checked (readColumns 128 0x236e07026d365538db81c0994c948e34e070261305038cb81c0974b934e2ee0702592c4b38b381c0944a120e28e07024d2646389381c09249110e20e0702452242386b81c0b85c2412040485381c0b85c241203f483b81c0b85c23d1e3d481b81c0cc662dd6e8e470ed5fce0703298e3a37cb81c0d4628e4de4e0703698e38373b81963726a0d85be35172381c035274b81c034276b81c034278b81c03427ab81c03427cb81c03427e381c035280381c035281b81c035283381c036284b81c037286381c038287b81c039289381c03a28a381c03c28bb81c03d28cb81c03f28e381c04128f381c042290381c044291381c047292381c049293381c04b293381c04e293381c051292b81c054291b81c057290b81c05a28fb81c05d28e381c06128d381c06528bb81c06928a381c06d288b81c071287381c075285b81c07a284381c07e282b81c083281b81c088280381c08d27f381c09327db81c09827cb81c09e27b381c0a527a381c0ab279381c0b2277b81c0ba276381c0c429947dcce070344e6b1419ac3c6690b199c1866503198c00660fe1973f065afb195be4654f81943e064cf71923dc644f71903dc63af718dbe0630f818abe8624fb186bf840000000000000000001b6c71703145c0c4171381c0c4271b81c0c5271b81c0c7271b81c0ca271b81c0cd271381c0d127035c4001dce0179381c0dd27a381c0d927b381c0d627bb81c0d327c381c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨160,168,224,240,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13917 :=
  Segment.checked (readColumns 128 0x80b81c0c7281381c0c4281381c0c2281381c0bf281381c0bd281381c0ba281381c0b8281381c0b5281381c0b3280b81c0b1280b81c0ae280b81c0ac280381c0aa280381c0a8280381c0a627fb81c0a427f381c0a227eb81c0a127e381c09f27db81c09e27d381c09c27c381c09b27bb81c09a27ab81c09827a381c097279381c096278381c095277381c094276381c094275381c093274381c093273381c092271b81c0922702485bc9216da485ae9216924c59a9316325057c9515ba585cce056a689f0e070364a06e070354a16e070348a26e07033ca32e070334a3ee07032ca4ae070324a54e07031ca5ee070314a68e07030ca70e070308a78e070304a80e070300a88e0702fca90e0702f8a96e0702f8a9ee0702f4aa4e0702f4aaae0702f4aaee0702f8ab4e0702f8ab8e0702fcabee0702fcac2e070300ac6e070304ac8e07030cacce070310acee070318ad0e070320ad2e070328ad4e070330ad4e070334ad6e07033cad6e070344ad6e07034cad6e070358ad4e070360ad4e070368ad2e070370ad2e01b43886cee61b2ba86c8ef1b13d06c0f91af3f86b7041ac4286ab101a8c606972376381c0d23a04c5e2e070330deae0703209f2e0703149fae07030ca00e070304a06e0702fca0ce0702f8a12e0702f0a18e0702eca1ee0702e8a22e0702e0a28e0702dca2ee0702d8a36e0702d4a3ce0702cca44e0702c8a4ce0702c0a56e0702b8a60e0702b4a6ee0702aca7ce0702a8a8ce0702a0a98e07029caa4e070294aaee070290ab6e07028cabce070288ac4e070284acae070280ad2e070280ad8e07027cadee07027cae52994b81c09f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12747 :=
  Segment.checked (readColumns 128 0x240e0702592c4c38fb81c0954a924e3ae070251284738e381c09349914e34e070245224238c381c09048100e2ce07023d1e3e389b81c08e470f0e20e0702391c3b386b81c0b75ba351a39484b81c0b65b2311838482b81c0b65b22d1636480381c0cb65ad96c8b458d55f6e0703418e3437a381c0d8638ccdd4e07037996323690c45bc31172381c030274b81c030276b81c030279381c03027b381c03027d381c03027eb81c030280b81c031282381c032284381c032285b81c033287381c034288381c036289b81c03728b381c03828c381c03a28db81c03c28eb81c03e28f381c04028fb81c04228fb81c044290381c046290381c049290381c04c290381c04f28f381c05228e381c05528d381c05828c381c05c28b381c05f289b81c063288b81c067287381c06b286381c06f285381c074283b81c078282b81c07d281b81c082280b81c08727fb81c08c27eb81c09227db81c09727cb81c09d27bb81c0a327ab81c0aa279b81c0b1278b81c0b9277381c0c2274b81c0cd200000000000000000000000000000000000006930c5b6bd1702ec5c4e0702e89c6e0702e89cae0702ec9cce0702f09cce0702f49cee0702fc9cee0703089cce0703149cae0703249c8e0703389c4e070350801f0e517d381c0de27e381c0db27eb81c0d727f381c0d327fb81c0d0280381c0cd280b81c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨160,168,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13724 :=
  Segment.checked (readColumns 128 0x1fce0703249fce0703189fce0703109fce0703049fce0702fc9fce0702f09fce0702e89fce0702dc9fce0702d49fce0702cc9fae0702c49fae0702bc9fae0702b49f8e0702ac9f8e0702a49f6e07029c9f4e0702949f2e07028c9f0e0702889eee0702809ece07027c9e8e0702789e6e0702749e2e07026c9e0e0702689dce0702649dae0702609d6e0702609d2e07025c9cee07025c9cae0702589c4e0702589c09616ea545b49516ba585a49616725c590981602645729b158a745cce017c381c0d8281b81c0d4286381c0d2289b81c0cf28d381c0cd290381c0cb293381c0c9295b81c0c7298381c0c529ab81c0c429d381c0c329f381c0c22a1381c0c12a3381c0c02a4b81c0bf2a6b81c0bf2a8381c0bf2a9b81c0bf2ab381c0bf2acb81c0bf2ae381c0c02af381c0c02b0381c0c12b1b81c0c22b2b81c0c32b3381c0c42b4381c0c62b4b81c0c72b5381c0c92b5b81c0cb2b6381c0cc2b6381c0ce2b6b81c0d02b6b81c0d22b6b81c0d42b6b81c0d62b6b81c0d82b6381c0db2b6381c0dd2b5b806d4e31b4b9c6ceec1b33c06c8f51b13e86c1001aec146b70b1abc446a7191a6c91d8e070344e873179381c0cb37b381c0c727d381c0c427f381c0c2280b81c0c0282381c0be283b81c0bc285381c0bb286b81c0b9288381c0b8289b81c0b728b381c0b628cb81c0b428e381c0b328fb81c0b2291b81c0b0293b81c0af296381c0ad298b81c0ac29c381c0aa29fb81c0a92a3b81c0a72a7381c0a62aa381c0a42acb81c0a32aeb81c0a22b0381c0a12b2381c0a12b3b81c0a02b5b81c0a02b7381c0a02b8ca250e070280ee92a95381c0a03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12780 :=
  Segment.checked (readColumns 128 0x90381c0954a928e3ce070251284738eb81c09349914e38e070245224238d381c09048100e30e07023d1e3e38b381c08e470f0e26e0702351a3a388381c08d468e4e1ae0702d96c8c460dd212e0702d96c8b458d520ae0702d56a8a450d1200e07032d96b55aa29143357db81c0d1630c8de8e0703618c30375381c0de650c0da42f16e8b85c8e0700b89d0e0700b89dae0700b49e2e0700b49eae0700b89f2e0700b89fae0700b8a00e0700bca06e0700bca0ee0700c0a14e0700c4a1ae0700c8a1ee0700cca24e0700d4a2ae0700d8a2ee0700e0a32e0700e4a36e0700eca38e0700f4a3ae070100a3ce070108a3ce070110a3ce07011ca3ce070128a3ae070134a36e070140a34e07014ca30e070158a2ce070168a28e070178a22e070184a1ee070194a1ae0701a4a16e0701b8a12e0701c8a0ee0701dca0ae0701f0a06e070204a02e0702189fee07022c9fce0702449f8e0702589f4e0702709f0e0702889ece0702a49e8e0702c09e4e0702e09dce0703049d2e07033480000000000000000000000000000000000001a0c316d2f45c0bb171381c0ba271b81c0ba272381c0ba272b81c0bb273381c0bd273381c0bf273381c0c2273381c0c5272b81c0c9271b81c0ce271381c0d420079ba85eee017cb81c0dc27d381c0d827db81c0d527e381c0d227eb81c0ce27f381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨160,168,240,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13872 :=
  Segment.checked (readColumns 128 0x1f2e0703309f2e0703249f2e07031c9f4e0703109f4e0703089f4e0702fc9f6e0702f49f6e0702e89f6e0702e09f6e0702d49f6e0702cc9f6e0702c49f6e0702bc9f6e0702b09f4e0702a89f4e0702a09f4e0702989f2e0702909f0e07028c9eee0702849ece0702809eae0702789e8e0702749e4e07026c9e2e0702689e0e0702649dce0702609d8e07025c9d6e0702589d2e0702549cee0702549cae0702509c4e0702509c09316ea4c5b49316ba485a492166a4858e9315fa4c57294173381609727c381c0d8281b81c0d5285b81c0d2289b81c0cf28d381c0cc290381c0ca293381c0c7295b81c0c5298381c0c329ab81c0c129cb81c0bf29eb81c0be2a0b81c0bc2a2b81c0bb2a4b81c0ba2a6381c0ba2a8381c0b92a9b81c0b92ab381c0b92acb81c0b92adb81c0b92af381c0ba2b0381c0ba2b1b81c0bb2b2b81c0bc2b3381c0be2b4381c0c02b4b81c0c12b5381c0c32b5b81c0c52b6381c0c72b6b81c0c92b6b81c0cb2b7381c0cd2b7381c0d02b7381c0d22b7381c0d42b7381c0d62b6b81c0d92b6b81c0db2b6381c0de2b5b846d4e51b4ba46ceee1b2bcc6c8f81b13f86bf041aec246b3111aac69d4e070344ea12378381c0cb3a4cb9e8e070318deee07030c9f4e0703009fae0702f8a00e0702f0a06e0702eca0ce0702e4a12e0702e0a18e0702dca1ce0702d8a22e0702d4a26e0702d0a2ce0702cca32e0702c8a38e0702c4a3ee0702c0a44e0702bca4ce0702b8a56e0702b4a62e0702b0a76e0702aca8ae0702a8a99168b381c0a93a946632e0702a0ead1b8db81c0a83ad4763ae07029cebce070298ac4e070298acae070294ad12492381c0a53b649a4ce070294edf2793b81c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 12917 :=
  Segment.checked (readColumns 128 0x8db81c0984c13ce34e0702592c4c38cb81c0954a928e30e070251284738bb81c09349914e2ae0702492443389b81c09148904e22e070241203f387381c08f478f4e16e0702dd6e8e470ed210e0702dd6e8d468e9208e0702d96c8c460e11fee07032d96b65b231183757d381c0d2628d8de6e0703618c34375381c0de650ccda43316e8c85c6e0700c89d0e0700c49d8e0700c49e2e0700c49eae0700c49f0e0700c49f8e0700c49fee0700c8a06e0700c8a0ce0700cca12e0700d0a18e0700d4a1ee0700d8a22e0700dca28e0700e4a2ce0700e8a32e0700f0a36e0700f8a3ae070100a3ee070108a42e070110a44e070118a46e070124a46e07012ca46e070138a42e070144a40e070150a3ce070160a38e07016ca32e07017ca2ee070188a28e070198a24e0701a8a1ee0701b8a18e0701cca14e0701dca0ee0701f0a0ae070204a06e070218a00e07022c9fce0702449f8e0702589f4e0702709f0e07028c9eae0702a49e6e0702c09e2e0702e09dae0703049d0e070334a5b1f197c5c65f1319743c65b0c19642465707194c146510419340864902191c046430118f4046390118cc0862d0318941440000000000000000000001b2c316fb045c0c0171381c0c0271b81c0c1271b81c0c2271b81c0c5271b81c0c7271b81c0cb271381c0cf27035440001dee0179381c0dc27a381c0d927b381c0d527bb81c0d227c381c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨160,168,240,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13652 :=
  Segment.checked (readColumns 128 0x1eae0703389eae0703309ece0703249ece07031c9ece0703109ece0703089eee0702fc9eee0702f49eee0702e89eee0702e09eee0702d89eee0702d09eee0702c49eee0702bc9ece0702b49ece0702ac9ece0702a49eae07029c9e8e0702989e6e0702909e4e07028c9e2e0702849e0e0702809dce07027c9dae0702749d8e0702709d4e07026c9d2e0702689cee0702649cae0702649c6e0702609c09816fa5c5b89716ca5c5ac9716925c59c9716425c5849815d2645669a1733814aa227cb81c0d8281b81c0d4286381c0d128a381c0cf28db81c0cc290b81c0ca293b81c0c8296381c0c6298b81c0c429b381c0c229d381c0c129fb81c0bf2a1b81c0be2a3b81c0bd2a5381c0bc2a7381c0bb2a8b81c0bb2aab81c0bb2ac381c0bb2ad381c0bb2aeb81c0bb2b0381c0bb2b1381c0bc2b2381c0bd2b3381c0be2b4381c0bf2b5381c0c12b5b81c0c22b6381c0c42b6b81c0c62b7381c0c82b7b81c0ca2b7b81c0cc2b8381c0ce2b8381c0d02b8381c0d32b8381c0d52b8381c0d72b7b81c0da2b7b81c0dc2b73806dae21b63986d6eb1b4bbc6d0f41b33e86c8ff1b0c146bf0b1adc486af1b75b81c0d13a9491e0e070328e972f7a381c0c637c381c0c227db81c0bf27f381c0bd280b81c0bb282381c0b9283b81c0b8285381c0b7286b81c0b5288381c0b4289381c0b328ab81c0b228bb81c0b128d381c0b028eb81c0af290381c0ae292381c0ad294381c0ac296381c0ac299381c0ab29e381c0aa2a3381c0a92a745e2ee0702a0ea91a8d381c0a73ac47238e07029ceb91e8f381c0a63b048240e070298ec92291381c0a53b3c8e46e070294ed52592b81c0a53b749e4ee070294ee32894381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 12620 :=
  Segment.checked (readColumns 128 0x236e07025d2e4d38d381c0954a928e32e070251284738c381c09349914e2ce070249244338ab81c09148904e26e070241203f388b81c08f478f4e1ce0702dd6e8e470ed216e0702dd6e8d468e5210e0702d96c8c460dd208e07032d96b65b22d163657fb81c0cb65b0582b65b22d163567d381c0d2620ccde6e0703618c32375381c0de650c4da23016e0c05c6e0700bc9d0e0700bc9d8e0700bc9e0e0700bc9e8e0700bc9f0e0700bc9f6e0700bc9fee0700c0a04e0700c0a0ae0700c4a10e0700c8a16e0700cca1ce0700d0a20e0700d4a26e0700dca2ae0700e0a2ee0700e8a34e0700f0a38e0700f8a3ce070100a3ee070108a40e070110a42e07011ca42e070124a40e070130a3ee07013ca3ae070148a36e070158a32e070164a2ee070174a2ae070184a24e070194a20e0701a4a1ce0701b4a16e0701c4a12e0701d8a0ee0701eca0ae070200a06e070214a02e0702289fee07023c9fae0702549f6e07026c9f0e0702889ece0702a09e8e0702bc9e2e0702dc9dce0703049d2e0703348024b1f19346464d16192c4c649101914386430d18fc3063b0b18dc2c6310c18a438400000000000000000000000001b0c316f3005c0bf171381c0c0271b81c0c0271b81c0c2271b81c0c4271b81c0c7271b81c0cb271381c0cf27035440001d4e3177381c0de278381c0db279381c0d7279b81c0d427a381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨168,176,224,240,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13910 :=
  Segment.checked (readColumns 128 0x7fb81c0c927fb81c0c6280381c0c4280381c0c1280381c0be280381c0bc280381c0b9280381c0b7280381c0b5280381c0b2280381c0b0280381c0ae27fb81c0ac27fb81c0a927fb81c0a727f381c0a527f381c0a327eb81c0a127e381c0a027db81c09e27cb81c09d27c381c09b27bb81c09a27ab81c09927a381c098279381c097278b81c096277b81c095276b81c094275b81c093274b81c092273b81c092272b81c091271381c0912702445ba9116d2445ac91168a445969216224c57a9415b2545d8e070375569937d381c0d8282b81c0d4286b81c0d128a381c0cf28db81c0cc290b81c0ca293381c0c8296381c0c6298b81c0c429ab81c0c229d381c0c129f381c0c02a1381c0be2a3381c0be2a4b81c0bd2a6b81c0bc2a8381c0bc2a9b81c0bc2ab381c0bc2acb81c0bc2adb81c0bd2af381c0bd2b0381c0be2b1381c0bf2b2381c0c02b3381c0c22b3b81c0c32b4b81c0c52b5381c0c72b5b81c0c92b5b81c0ca2b6381c0cc2b6381c0ce2b6b81c0d02b6b81c0d22b6b81c0d42b6381c0d72b6381c0d92b6381c0db2b5b81c0de2b53806d2e41b43a06cced1b2bc86c6f71b0bf06bd021ae4206b30d1aac59c6e07036cea11f76381c0d03a4ca9e2e07032cdeae07031c9f2e0703109f8e0703089fee070300a04e0702f8a0ae0702f4a10e0702eca16e0702e8a1ce0702e4a20e0702e0a26e0702dca2ce0702d4a32e0702d0a38e0702cca3ee0702c4a46e0702c0a50e0702b8a5ae0702b4a66e0702aca76e0702a8a86e0702a0a94e070298aa0e070294aaae070290ab2e07028cabae070288ac2e070284ac8e070280acee070280ad6e070280add2793b81c09f3) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 12733 :=
  Segment.checked (readColumns 128 0x240e070261305038fb81c0974b934e3ce0702552a4a38eb81c0944a120e36e07024d264638cb81c0924910ce2ee070245224138ab81c090480fce24e07023d1e3d387b81c08e470f0e18e0702dd6e8d468e9210e0702d96c8c460e1208e07032d96b65b231183757fb81c0cb65ad96c8b458d95f2e07034d8a35379381c0d9638d0dd0e0658cc9a63216f8c45c8e0700c49d2e0700c49dae0700c49e4e0700c09eae0700c49f2e0700c49fae0700c4a00e0700c8a08e0700c8a0ee0700cca14e0700d0a1ae0700d4a20e0700d8a26e0700e0a2ae0700e4a30e0700eca34e0700f0a38e0700f8a3ce070100a3ee070108a40e070114a40e07011ca42e070128a42e070130a40e07013ca3ce070148a38e070154a34e070164a30e070170a2ce070180a26e070190a22e0701a0a1ce0701b0a18e0701c0a14e0701d0a0ee0701e4a0ae0701f8a06e07020ca02e0702209fee0702349fae07024c9f6e0702609f2e0702789eee0702909eae0702ac9e6e0702c89e0e0702e89dae0703109cee070340800000000000000000000000000000000000001a8c516e3005c0be171381c0be272381c0be272b81c0be272b81c0c0273381c0c2273381c0c4272b81c0c7272381c0cb271b81c0d0270358401eee217cb81c0dd27db81c0d927e381c0d627eb81c0d227f381c0cf27fb81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨168,176,240,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13819 :=
  Segment.checked (readColumns 128 0x7b381c0ce27b381c0cc27bb81c0c927bb81c0c627c381c0c427c381c0c127c381c0bf27cb81c0bc27cb81c0ba27cb81c0b727cb81c0b527cb81c0b327cb81c0b027cb81c0ae27cb81c0ac27cb81c0aa27cb81c0a827c381c0a627bb81c0a427b381c0a227ab81c0a127a381c09f279b81c09e279381c09c278b81c09b278381c09a277381c098276b81c097275b81c096274b81c095273b81c095272b81c094271b81c09327024c5be9216e2485b29216aa485a292165a4858a9215f24856e93176381c0dd56a58df6e07035ca0ae070350a1ae070344a2ae070338a36e07032ca42e070324a4ee07031ca58e070310a62e070308a6ce070300a76e0702f8a7ee0702f4a86e0702eca8ee0702e8a94e0702e4a9ce0702e0aa2e0702e0aa8e0702e0aaee0702e0ab4e0702e0abae0702e0abee0702e0ac4e0702e4ac8e0702e8acce0702ecad0e0702f4ad2e0702f8ad6e070300ad8e070308adae070310adce070318adce070320adee070328adee070330ae0e07033cae0e070344ae0e07034cae0e070354adee070360adee070368adce070374adae01b638c6d6e81b53b06d0f11b33dc6c8fc1b14086c1081aec41c4e07036ceb31875b81c0d03aac85e0e070328e9f2a79b81c0c63a2cd9eee070308df4e0703009fae0702f8a00e0702f0a04e0702e8a0ae0702e4a10e0702dca16e0702d8a1ae0702d4a20e0702d0a24e0702cca2ae0702c8a2ee0702c4a34e0702c4a3ae0702c0a40e0702b8a46e0702b8a4ee0702b4a58e0702b0a6ae0702aca80e0702a8a95158ab81c0a93a846230e0702a0ea91a8d381c0a73acc7238e07029cebb1e8f381c0a63b048240e070298ec92291381c0a53b3c8e46e070294ed52592b81c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13008 :=
  Segment.checked (readColumns 128 0x8db81c09a4d14ce34e070261305038d381c0974b934e32e0702592c4b38bb81c0944a120e2ce07024d264638a381c09249110e24e0702452242388381c09048100e1ae0702e1708f478f9214e0702dd6e8e470f120ee0702dd6e8e470ed206e07033198b75ba351a3957f381c0cc620e0df2e0703518837379381c0da630d4dcee0658d09a63416f0cc5c8e0700c89d0e0700c89d8e0700c89e0e0700c89e8e0700c89f0e0700c89f8e0700c89fee0700cca04e0700cca0ae0700d0a10e0700d4a16e0700d8a1ce0700dca22e0700e0a26e0700e4a2ce0700eca30e0700f4a34e0700f8a38e070100a3ce070108a40e070114a44e07011ca46e070124a48e070130a46e07013ca44e070148a40e070154a3ce070160a38e070170a32e07017ca2ee07018ca28e07019ca24e0701aca1ee0701bca18e0701d0a14e0701e0a0ee0701f4a0ae070208a04e07021ca00e0702309fce0702489f8e07025c9f2e0702749eee0702909eae0702a89e6e0702c89e0e0702e89d8e07030c9cee070340a5f1b19845465f11197c3465d09196c1c6570419540865301193c0064aff1923f8644fe1903f463afd18dbf8630fe18ac00625011864144000000000000000000001b4c61703105c0c3171381c0c4271381c0c5271b81c0c7271b81c0c9271b81c0cd271381c0d127035c40001dce0178b81c0db279381c0d827a381c0d427ab81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨168,176,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13718 :=
  Segment.checked (readColumns 128 0x7e381c0ca27e381c0c827e381c0c527eb81c0c327eb81c0c027eb81c0be27eb81c0bb27eb81c0b927eb81c0b727e381c0b427e381c0b227e381c0b027e381c0ae27db81c0ac27db81c0aa27d381c0a827d381c0a627cb81c0a427c381c0a227bb81c0a127b381c0a027a381c09e279b81c09d279381c09c278381c09b277b81c09a276b81c099275b81c098275381c097274381c096273381c096271b81c0952702545be9516e2545b29416aa545a29516625858c9715fa6056e9915826c5d8e0703749f6e07035ca0ae070350a1ce070344a2ae070338a38e070330a44e070328a4ee070320a5ae070318a64e070314a6ee07030ca76e070308a7ee070304a86e070300a8ee0702fca96e0702f8a9ce0702f8aa4e0702f8aaae0702f8ab0e0702f8ab6e0702f8abae0702f8ac0e0702fcac4e0702fcac8e070300acce070304ad0e07030cad2e070310ad6e070318ad8e070320adae070324adae07032cadce070334adce07033cadee070344adee07034cadee070354adee07035cadce070364adce070370adae070378ad8e11b5b946d4ea1b43b86cef31b2be06c6fd1b0c0c6bd091adc3c6af1771b81c0db3a9481dae070340e972b79381c0ca37b381c0c627d381c0c327eb81c0c1280381c0bf282381c0bd283b81c0bc284b81c0ba286381c0b9287b81c0b7289381c0b628a381c0b528bb81c0b428d381c0b228eb81c0b1290b81c0b0292381c0ae294b81c0ad297381c0ab29a381c0aa29db81c0a82a2381c0a72a6381c0a52a9381c0a42abb81c0a32adb81c0a22afb81c0a12b1381c0a12b3381c0a02b4b81c0a02b649a4ce070280edf2793b81c0a03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 12783 :=
  Segment.checked (readColumns 128 0x90381c0974b938e3ee0702592c4b38f381c0944a120e38e07024d264638db81c09249110e32e070245224138bb81c090480fce2ae07023d1e3d389381c08e470ece1ee0702dd6e8d468e5218e0702d96c8c460e1210e0702d96c8b458d9208e07032d96b65b22d163557fb81c0ca628d0df4e07034d8832379381c0d9630c4dd0e0650c09a63016f0bc5c8e0700bc9d0e0700b89dae0700b89e2e0700b89eae0700b89f2e0700bc9f8e0700bca00e0700bca06e0700c0a0ce0700c4a12e0700c8a18e0700cca1ee0700d0a24e0700d4a28e0700dca2ce0700e0a32e0700e8a36e0700f0a38e0700f8a3ae070100a3ce07010ca3ce070114a3ce070120a3ce070128a3ae070134a38e070140a34e070150a30e07015ca2ce070168a28e070178a24e070188a1ee070198a1ae0701a8a16e0701b8a12e0701cca0ee0701dca0ae0701f0a06e070204a02e0702189fee0702309fae0702449f6e07025c9f4e0702749f0e07028c9ece0702a89e8e0702c49e2e0702e89dae07030c9cee070340800000000000000000000000000000000000001a4c516db005c0be171381c0bd271b81c0bd272381c0be272b81c0bf273381c0c1273381c0c4272b81c0c7272381c0cb271b81c0d0270358401e6e417b381c0de27c381c0da27cb81c0d727d381c0d427db81c0d027e381c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨168,176,240,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13605 :=
  Segment.checked (readColumns 128 0x79381c0d0279b81c0ce279b81c0cb279b81c0c927a381c0c627a381c0c327a381c0c127ab81c0bf27ab81c0bc27ab81c0ba27ab81c0b827ab81c0b527ab81c0b327ab81c0b127ab81c0af27ab81c0ac27a381c0aa27a381c0a8279b81c0a7279381c0a5278b81c0a4278381c0a2277b81c0a1277381c09f276b81c09e276381c09d275381c09c274b81c09a273b81c099273381c099272381c098271381c09727025c5ba9616da585b09616aa585a29616625858c9616025c572971592645d8e0703749f6e07035ca0ae07034ca1ce070344a2ae070338a38e07032ca44e070324a50e07031ca5ae070314a66e07030ca6ee070304a78e070300a80e0702f8a88e0702f4a90e0702f0a98e0702eca9ee0702e8aa6e0702e8aace0702e4ab2e0702e4ab8e0702e4abee0702e8ac2e0702e8ac8e0702ecacce0702ecad0e0702f0ad4e0702f8ad6e070300adae070304adce07030cadee070314ae0e07031cae0e070324ae2e07032cae2e070334ae4e07033cae4e070348ae4e070350ae4e070358ae2e070364ae2e07036cae0e070378adee01b73946dae91b63b86d4f31b43e06ccfe1b240c6c5091afc45c4e07036ceb71a76381c0cf3abc89e0e070324ea32b7a381c0c53a44ddf0e070308df6e0702fc9fce0702f4a02e0702e8a08e0702e4a0ee0702dca12e0702d8a18e0702d4a1ee0702cca22e0702c8a28e0702c4a2ce0702c4a32e0702c0a36e0702bca3ce0702b8a42e0702b4a4ae0702b0a50e0702aca5ae0702a8a6ae0702a4a82e0702a0a97158ab81c0a83a8c6230e07029cead1b8db81c0a73ad4763ae070298ebd1f8fb81c0a63b148642e070294ecd2391b81c0a53b4c9248e070294ed92693381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12714 :=
  Segment.checked (readColumns 128 0x8db81c0994c944e34e07025d2e4e38d381c0964b12ce30e0702552a4938bb81c09349918e2ce070249244438a381c09148908e24e0702412040388381c08f478f8e1ae0702dd6e8e470f1214e0702dd6e8d468e920ee0702d96c8c460e1206e07032d96b65b231183757f381c0cd610d8df2e0703518634379381c0da628ccdd0e0650c89a63116e8c45c6e0700c09d0e0700c09d8e0700c09e0e0700bc9e8e0700c09eee0700c09f6e0700c09fce0700c0a02e0700c4a0ae0700c8a10e0700cca14e0700d0a1ae0700d4a20e0700d8a24e0700dca28e0700e4a2ee0700eca32e0700f0a36e0700f8a3ae070100a3ee070108a40e070114a42e07011ca42e070128a40e070134a3ee070140a3ae07014ca36e070158a32e070168a2ee070174a2ae070184a24e070194a20e0701a4a1ce0701b8a16e0701c8a12e0701dca0ee0701eca0ae070200a04e070214a00e07022c9fce0702409f8e0702589f4e0702709f0e07028c9ece0702a49e6e0702c49e2e0702e49dae07030c9cee0703408024f1a19445464f1219343c64b0d19242c64509190c2063f0718ec1c6370718c41c62b08188c2c40000000000000000000000001b4c517030c5c0c3171381c0c3271381c0c4271b81c0c6271b81c0c9271381c0cd271381c0d127035c40001d2e2176b81c0dd277b81c0da278381c0d7279381c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨160,176,224,256,81920,98304⟩ := (cutF 90112 (cutA 168 (cutB 240 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutB 240 (cutF 86016 b4_ok b5_ok) (cutF 86016 b6_ok b7_ok))) (cutA 168 (cutB 240 (cutF 94208 b8_ok b9_ok) (cutF 94208 b10_ok b11_ok)) (cutF 94208 (cutB 240 b12_ok b13_ok) (cutB 240 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
