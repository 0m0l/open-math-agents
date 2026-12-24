import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
def b0 : Box := ⟨16,20,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 64 7919 :=
  Segment.checked (readColumns 64 0x9a4046590b1000000000000077381c0d527b381c0d027e381c0cd280b81c0cb283381c0c9285b81c0c7287b81c0c628a381c0c528cb81c0c328eb81c0c2291381c0c1293b81c0c0295b81c0be298381c0bd29ab81c0bc29d381c0ba29fb81c0b92a2381c0b72a4b81c0b52a7381c0b32a9381c0b12ab381c0b02adb81c0ae2afb81c0ac2b1381c0aa2b3381c0a82b4b81c0a72b6381c0a52b7b81c0a42b9381c0a32bab81c0a32bc381c0a32bd381c0a22beb81c0a32bfb81c0a32c0b81c0a42c1b81c0a52c2b81c0a62c3b81c0a82c4b81c0aa2c5381c0ac2c6381c0af2c6b81c0b12c7381c0b52c7b81c0b82c8381c0bc2c8b81c0c12c8b81c0c62c9381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c64 : Segment b0 64 128 5741 :=
  Segment.checked (readColumns 64 0x228e0702b4a24e0702aca22e0702a8a20e0702a0a1ce07029ca1ae070298a16e070290a12e07028ca0ee07028ca0ae070288a06e070284a02e0702849fce0702809f8e0702809f4e0702809eee07027c9eae07027c9e4e07027c9dee07027c9d8e0702809d4e0702809cee0702809c8e0702849c0a116e2885aca3166290586a5178b81c0db27db81c0d8281b81c0d5284b81c0d2287b81c0d028a381c0cd28cb81c0cb28eb81c0ca291381c0c8292b81c0c7294b81c0c6296381c0c6297b81c0c6299381c0c629ab81c0c629c381c0c629d381c0c729e381c0c829f381c0c92a0381c0ca2a0b81c0cb2a1381c0cd2a2381c0ce2a2b81c0d02a2b81c0d12a3381c0d32a3381c0d52a3381c0d82a2b81c0da2a2b81c0dc2a2380684e21a0b9c67ced19e3cc670f91) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 192 3995 :=
  Segment.checked (readColumns 64 0x17a9e163a6059e9416aa445b48f16fa345c4e0702309c8e0702309cce0702309cee0702309d2e0702349d4e0702349d8e0702389dae0702409dce0702449dee07024c9e0e0702549e0e07025c9e2e0702649e2e0702709e2e07027c9e2e0702889e2e0702989e0e0702a49dee0702b49dce0702c89d8e0702dc9d6e0702f09d2e07030c9cce0703289c6e070354a18fc1873c8620e818938c626e018a381c0dc28ab81c0d928b381c0d628bb81c0d328bb81c0d128c381c0ce28c381c0cb28c381c0c828c381c0c628c381c0c328c381c0c128c381c0be28c381c0bc28c381c0ba28bb81c0b728bb81c0b528b381c0b328ab81c0b128a381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c192 : Segment b0 192 256 8892 :=
  Segment.checked (readColumns 64 0x77381c02e271b81c0de6f36db6d56ab2994b45a21d0e2d873381c02d277b81c02d27ab81c02d27db81c02e280381c02e282381c02f284381c02f286381c030287b81c031289381c03328ab81c03428c381c03528d381c03728e381c03828f381c03a28fb81c03c290381c03e290b81c040291381c043291b81c045291b81c047291b81c04a291381c04d291381c050290b81c053290381c05628f381c05928e381c05d28cb81c06128bb81c06428ab81c068289381c06d288381c071287381c075285b81c07a284b81c07f283b81c083282b81c088281b81c08d280b81c09227fb81c09727eb81c09c27e381c0a127d381c0a627c381c0ac27bb81c0b127ab81c0b7279b81c0bd278381c0c3276b81c0cb273381c0d6200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join (Segment.join b0c0 b0c64 (by decide) (by decide)) (Segment.join b0c128 b0c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b1 : Box := ⟨20,24,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 64 7880 :=
  Segment.checked (readColumns 64 0x272fa19a40865b0d100000000000074b81c0d9279b81c0d127cb81c0ce27fb81c0cb282381c0c9284381c0c8286b81c0c6288b81c0c528b381c0c428db81c0c328fb81c0c1292381c0c0294b81c0bf297381c0be299381c0bc29bb81c0bb29eb81c0b92a0b81c0b82a3381c0b62a5b81c0b42a8381c0b32aa381c0b12ac381c0af2ae381c0ad2b0381c0ab2b2381c0a92b4381c0a72b5b81c0a62b7381c0a52b8b81c0a42ba381c0a32bb381c0a32bcb81c0a32bdb81c0a32bf381c0a32c0381c0a42c1381c0a52c2381c0a62c3381c0a72c4381c0a92c4b81c0ab2c5b81c0ad2c6381c0b02c6b81c0b32c7381c0b72c7b81c0ba2c8381c0bf2c8b81c0c32c9381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c64 : Segment b1 64 128 5835 :=
  Segment.checked (readColumns 64 0x89b81c0ae289381c0ac288b81c0aa288381c0a9287381c0a7286b81c0a6285b81c0a5285381c0a3284381c0a3283381c0a2282381c0a1280b81c0a027fb81c0a027eb81c0a027d381c09f27c381c09f27ab81c09f279b81c09f278381c09f276b81c09f275b81c09f274381c09f272b81c0a0271381c0a026f2845b0a216828c58ea4176381c0dd5d2a0df0e070364a00e070358a0ee07034ca1ae070340a24e070338a2ee070330a38e070328a40e070320a48e07031ca50e070318a58e070314a5ee070314a64e070314a6ae070314a6ee070314a74e070318a78e07031ca7ce070320a80e070324a82e070328a86e07032ca88e070334a8ae070338a8ce070340a8ee070348a8ee070350a8ee070358a8ee070360a8ce070368a8ce070374a8ae01a1b8c684e819fbb867af41) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 192 3851 :=
  Segment.checked (readColumns 64 0x5fa7c59099167a545ac9216da405c08e171381c08e272381c08d273381c08d274381c08e274b81c08e275381c08f276381c090276b81c092277381c093277b81c095277b81c097278381c099278381c09c278b81c09e278b81c0a1278381c0a5278381c0a8277b81c0ac277381c0b0276b81c0b5275b81c0ba274b81c0c0273b81c0c7272381c0d020863d861eec188394624e0189b81c0dd28a381c0da28ab81c0d728b381c0d428b381c0d228bb81c0cf28bb81c0cc28c381c0c928c381c0c728c381c0c428c381c0c228c381c0bf28bb81c0bd28bb81c0ba28bb81c0b828b381c0b628b381c0b428ab81c0b128a381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c192 : Segment b1 192 256 8972 :=
  Segment.checked (readColumns 64 0x78b81c02e274381c087438b4dc02d175b81c02d279381c02d27c381c02e27eb81c02e281381c02e283381c02f285381c030287381c031288b81c03228a381c03328b381c03528cb81c03628db81c03828eb81c03928f381c03b290381c03d290b81c03f291381c041291381c044291b81c046291b81c049291b81c04b291381c04e290b81c051290381c05428fb81c05828eb81c05b28db81c05f28c381c06228b381c06628a381c06b288b81c06f287b81c073286381c078285381c07c284381c081283381c086282381c08b281381c090280381c09527f381c09a27e381c09f27db81c0a427cb81c0a927bb81c0ae27ab81c0b4279b81c0ba278b81c0c0277381c0c8275381c0d1200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join (Segment.join b1c0 b1c64 (by decide) (by decide)) (Segment.join b1c128 b1c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b2 : Box := ⟨16,24,272,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 64 7928 :=
  Segment.checked (readColumns 64 0x282f019f3d8676fd19b41065f0e1000000000075381c0d827a381c0d027d381c0cc280381c0c9282381c0c7284b81c0c5286b81c0c4289381c0c328b381c0c228db81c0c128fb81c0c0292381c0bf294b81c0be297381c0bd299b81c0bd29c381c0bb29eb81c0ba2a1381c0b92a3381c0b82a5b81c0b62a8381c0b52aa381c0b32ac381c0b22ae381c0b02b0381c0ae2b2381c0ac2b3b81c0ab2b5381c0aa2b6b81c0a92b8381c0a82b9b81c0a72bab81c0a72bc381c0a72bd381c0a72be381c0a72bfb81c0a82c0b81c0a92c1b81c0aa2c2b81c0ab2c3381c0ad2c4381c0af2c5381c0b12c5b81c0b42c6381c0b72c6b81c0ba2c7381c0be2c7b81c0c22c8381c0c72c8b81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c64 : Segment b2 64 128 6193 :=
  Segment.checked (readColumns 64 0x8a381c0ac28a381c0aa289b81c0a8288b81c0a7288381c0a5287381c0a4286b81c0a3285b81c0a1285381c0a0284381c09f283381c09e282381c09d280b81c09c27fb81c09c27e381c09b27d381c09b27bb81c09b27a381c09a278b81c09a277381c09a275b81c09a274381c09a272b81c09b27026c5ba9b16b2705989c162a745dae07037976a037c381c0da57a98e02e07035ca10e070350a1ce070344a28e070338a32e07032ca3ae070320a44e070318a4ce070314a52e07030ca5ae070308a60e070304a66e070304a6ce070304a72e070304a78e070308a7ce070308a80e07030ca84e070310a88e070318a8ae07031ca8ee070320a90e070328a92e070330a94e070338a94e070340a94e070348a94e070350a94e07035ca94e070364a92e070370a90e070378a8ee11a2b98686eb1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 192 3596 :=
  Segment.checked (readColumns 64 0x26304197c106590519541864f07191c246410b18d43c400017ca216426c59e9716aa545b69416fa4c5c093171b81c093272381c093272b81c094273381c094273b81c095274381c097274b81c098275381c09a275381c09d275b81c09f275b81c0a2275b81c0a5275b81c0a8275b81c0ab275b81c0af275381c0b3274b81c0b8274381c0bd273381c0c3272b81c0cb271381c0d520082be0612ec18639461ce1188381c0dd288b81c0da289381c0d7289b81c0d428a381c0d128ab81c0ce28ab81c0cb28b381c0c828b381c0c628bb81c0c328bb81c0c028bb81c0bd28bb81c0bb28bb81c0b828b381c0b628b381c0b328b381c0b128ab81c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c192 : Segment b2 192 256 9759 :=
  Segment.checked (readColumns 64 0x1dae0700bc9c6e06d8b89c02e175b81c02e279381c02e27bb81c02e27eb81c02f280b81c02f283381c030285381c030287381c031288b81c03228a381c03328bb81c03528d381c03628e381c03828fb81c039290b81c03b291381c03d292381c03f292b81c041293b81c044294381c046294b81c048294b81c04b294b81c04e295381c051294b81c054294381c057293381c05a292381c05e290b81c06128f381c06528db81c06928bb81c06d28a381c071288b81c076287381c07a286381c07f284b81c083283381c088282381c08d281381c09227fb81c09727eb81c09c27db81c0a127cb81c0a727bb81c0ad27a381c0b3279381c0b929e4a9dee070300e7f2276381c0c93a0469cae070354e83131a044067f0d19f42c67b0919dc1c6750619c41466f0419ac10667041) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join (Segment.join b2c0 b2c64 (by decide) (by decide)) (Segment.join b2c128 b2c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b3 : Box := ⟨16,24,272,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 64 8023 :=
  Segment.checked (readColumns 64 0x284f219fbe0678fe19bc18661101000000000075381c0d827a381c0cf27db81c0cb280b81c0c8282b81c0c5285381c0c4287b81c0c2289b81c0c128c381c0c028e381c0bf290b81c0be293381c0bd295381c0bd297b81c0bc29a381c0bb29cb81c0ba29f381c0b92a1b81c0b82a4381c0b72a6b81c0b62a8b81c0b42ab381c0b32ad381c0b22af381c0b02b1381c0ae2b3381c0ad2b4b81c0ac2b6381c0ab2b7b81c0aa2b9381c0a92bab81c0a92bbb81c0a82bd381c0a82be381c0a82bfb81c0a82c0b81c0a92c1b81c0aa2c2b81c0ab2c3b81c0ac2c4b81c0ad2c5381c0af2c6381c0b22c6b81c0b42c7b81c0b72c8381c0ba2c8b81c0be2c9381c0c22c9b81c0c72c9b81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c64 : Segment b3 64 128 5994 :=
  Segment.checked (readColumns 64 0x88b81c0b0288381c0ae287b81c0ac287381c0aa286b81c0a9285b81c0a7285381c0a6284381c0a5283381c0a3282b81c0a2281b81c0a1280b81c0a027fb81c0a027e381c09f27d381c09f27bb81c09e27ab81c09e279381c09e277b81c09e276381c09e274b81c09e273381c09e271b81c09e26fa7c5b49f16927c594a01612845dae0703756ea537cb81c0da280b81c0d7284381c0d4287b81c0d128a381c0ce28cb81c0cc28f381c0ca291b81c0c8293b81c0c6295381c0c5297381c0c4298b81c0c329ab81c0c329bb81c0c329d381c0c329eb81c0c329fb81c0c42a0b81c0c52a1b81c0c62a2b81c0c72a3b81c0c82a4381c0ca2a4b81c0cb2a5381c0cd2a5b81c0cf2a6381c0d12a6381c0d32a6381c0d52a6381c0d82a5b81c0da2a5381c0dc2a4b80690e31a3ba068aed1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 192 3436 :=
  Segment.checked (readColumns 64 0x26307197c1c6590819542064f0919242c6430d18e440400017c9f16426459e9616aa505b49216fa485c091171381c091272381c091272b81c092273381c093273b81c094274381c095274b81c097274b81c099275381c09b275381c09e275b81c0a0275b81c0a3275b81c0a7275b81c0aa275381c0ae275381c0b2274b81c0b7274381c0bd273b81c0c3272b81c0ca271381c0d42000803d460cea184394616e0186381c0dd287381c0da287b81c0d7288381c0d4288b81c0d1288b81c0ce289381c0cc289381c0c9289b81c0c6289b81c0c3289b81c0c1289b81c0be289b81c0bb289b81c0b9289381c0b6289381c0b4289381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c192 : Segment b3 192 256 9735 :=
  Segment.checked (readColumns 64 0x76b81c02c271b81b62c2700b05d6e0700ac9e2e0700b09eee0700b09f8e0700b0a02e0700b4a0ae0700b4a14e0700b8a1ae0700bca22e0700c0a28e0700c4a2ee0700c8a32e0700d0a38e0700d4a3ce0700dca40e0700e4a42e0700eca46e0700f4a48e0700fca4ae070104a4ce070110a4ee070118a4ee070124a4ee070130a4ee07013ca4ee070148a4ae070154a46e070160a42e070170a3ce070180a36e07018ca32e07019ca2ce0701aca26e0701c0a20e0701d0a1ce0701e4a16e0701f4a12e070208a0ee07021ca08e070230a04e070244a00e0702589fce07026c9f8e0702809f4e0702989f0e0702b09eae0702c89e6e0702e09e0e070300a792776381c0c839fc79cae070354e811719fc5067d1119ec3c6790d19dc2c6730a19c42466d0819a41c667071) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join (Segment.join b3c0 b3c64 (by decide) (by decide)) (Segment.join b3c128 b3c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b4 : Box := ⟨16,20,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 64 8106 :=
  Segment.checked (readColumns 64 0x9bc1065f0e1000000000000077b81c0d427bb81c0ce27f381c0cb281b81c0c8284381c0c6286b81c0c4289381c0c328b381c0c228db81c0c0290381c0bf292381c0be294b81c0bd297381c0bc299b81c0bb29c381c0ba29eb81c0b82a1381c0b72a3b81c0b62a6381c0b42a8b81c0b32ab381c0b12ad381c0b02af381c0ae2b1b81c0ad2b3381c0ab2b5381c0aa2b6b81c0a92b8b81c0a82ba381c0a72bbb81c0a62bcb81c0a62be381c0a52bfb81c0a52c0b81c0a52c2381c0a52c3381c0a62c4381c0a72c5381c0a82c6381c0a92c6b81c0ab2c7b81c0ad2c8381c0af2c9381c0b22c9b81c0b52ca381c0b82cab81c0bc2cb381c0c12cb381c0c62cbb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c64 : Segment b4 64 128 5366 :=
  Segment.checked (readColumns 64 0x218e0702d0a16e0702c8a14e0702c4a12e0702bca0ee0702b8a0ce0702b4a08e0702aca06e0702aca02e0702a89fee0702a49fae0702a09f4e0702a09f0e0702a09ece07029c9e8e07029c9e2e07029c9dee07029c9d8e07029c9d4e07029c9cee07029c9cae0702a09c4e0702a09bea916daa85acab1672b0588ae1079381c0da27e381c0d7282381c0d5285381c0d2288381c0d028b381c0ce28db81c0cd28fb81c0cb292381c0ca293b81c0c9295b81c0c9297b81c0c8299381c0c829ab81c0c829c381c0c829d381c0c829e381c0c929fb81c0ca2a0b81c0cb2a1381c0cc2a2381c0cd2a2b81c0ce2a3381c0d02a3b81c0d12a4381c0d32a4b81c0d52a4b81c0d72a4b81c0d92a4381c0db2a4381c0de2a3b8068ae51a23a8682ef19fbd4676fc1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 192 3673 :=
  Segment.checked (readColumns 64 0x1789a16325059a90169a385b28c16f2285c089171b81c089272b81c089273b81c089274381c08a274b81c08b275b81c08c276381c08d276b81c08f277381c090277381c092277b81c095277b81c097278381c09a278381c09d278381c0a0277b81c0a4277b81c0a8277381c0ac276b81c0b0276381c0b5275381c0bb274b81c0c2273381c0ca271b81c0d4200823c8610ea185394616e1186b81c0de287381c0db287b81c0d9287b81c0d6288381c0d4288381c0d1288381c0ce288381c0cc288b81c0c9288b81c0c7288381c0c5288381c0c2288381c0c0287b81c0be287b81c0bc287381c0ba287381c0b8286b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c192 : Segment b4 192 256 9043 :=
  Segment.checked (readColumns 64 0x1dce0700a49c6e070379ba28373381c028277b81c02827ab81c02927db81c029280381c029282381c02a284381c02b285b81c02c287b81c02d289381c02e28a381c02f28b381c03128cb81c03228d381c03428e381c03628eb81c03828f381c03a28fb81c03c28fb81c03e28fb81c04128fb81c04328fb81c04628fb81c04928f381c04c28eb81c04f28e381c05228d381c05528c381c05928bb81c05d28ab81c061289b81c065288b81c069287b81c06e286b81c072285b81c077285381c07c284381c080283381c085282381c08a281b81c090280b81c095280381c09a27f381c09f27e381c0a427db81c0aa27cb81c0af27bb81c0b527ab81c0bb279381c0c2277381c0ca273b81c0d6200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join (Segment.join b4c0 b4c64 (by decide) (by decide)) (Segment.join b4c128 b4c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b5 : Box := ⟨20,24,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 64 8067 :=
  Segment.checked (readColumns 64 0x278fd19bc146610f100000000000075381c0d827a381c0d027db81c0cc280b81c0c9283381c0c7285b81c0c5287b81c0c328a381c0c228c381c0c128eb81c0c0291381c0be293381c0bd295b81c0bc298381c0bb29ab81c0ba29d381c0b92a0381c0b82a2b81c0b62a5381c0b52a7b81c0b42a9b81c0b22ac381c0b12ae381c0af2b0381c0ae2b2381c0ac2b4381c0ab2b6381c0a92b7b81c0a82b9381c0a72bab81c0a72bc381c0a62bdb81c0a52beb81c0a52c0381c0a52c1381c0a52c2381c0a62c3b81c0a62c4b81c0a72c5b81c0a92c6381c0aa2c7381c0ac2c7b81c0ae2c8b81c0b12c9381c0b42c9b81c0b72ca381c0ba2cab81c0bf2cb381c0c32cb381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c64 : Segment b5 64 128 5458 :=
  Segment.checked (readColumns 64 0x218e0702d0a16e0702cca14e0702c4a12e0702bca0ee0702b8a0ce0702b4a0ae0702b0a06e0702a8a02e0702a89fee0702a49fae0702a09f6e0702a09f2e07029c9eee07029c9e8e07029c9e4e0702989e0e0702989dae0702989d6e0702989d0e0702989cae07029c9c6e07029c9c0a816e2a45b0aa1692ac590ad15f2bc5dae0703709f0e070360a02e070358a10e07034ca1ce070344a28e07033ca32e070334a3ce070330a44e070328a4ce070324a54e070320a5ce070320a62e07031ca68e07031ca6ee07031ca74e070320a78e070320a7ee070324a82e070328a86e07032ca88e070330a8ce070334a8ee070338a90e070340a92e070344a94e07034ca94e070354a94e07035ca94e070364a92e070370a92e070378a90e11a339868aeb1a13c0680f61) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 192 3533 :=
  Segment.checked (readColumns 64 0x5ea6c58e951672445a88f16ca345bc8c17022c5c6e07022c9cae07022c9cee07022c9d0e0702309d2e0702349d6e0702389d8e07023c9dae0702449dae0702489dce0702549dee07025c9dee0702649dee0702709dee07027c9dee07028c9dee0702989dce0702a89dae0702bc9d8e0702d09d6e0702e49d2e0702fc9cee0703189cae07033c801fcfa182bb0610e6185388616e0186b81c0dc286b81c0da287381c0d7287b81c0d4287b81c0d2288381c0cf288381c0cd288381c0ca288381c0c8288381c0c5288381c0c3287b81c0c1287b81c0bf287b81c0bc287381c0ba287381c0b8286b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c192 : Segment b5 192 256 9136 :=
  Segment.checked (readColumns 64 0x78b81c029274381c085428a4dc028175b81c028279381c02927c381c02927eb81c029281381c02a283381c02a285381c02b286b81c02c288381c02d289b81c02f28ab81c03028c381c03128cb81c03328db81c03528eb81c03728f381c03928f381c03b28fb81c03d28fb81c03f290381c04228fb81c04428fb81c04728f381c04a28f381c04d28eb81c05028db81c05428cb81c05728c381c05b28b381c05f28a381c063289381c067288381c06b287381c070286381c074285381c079284b81c07e283b81c083282b81c088281b81c08d281381c092280381c09727fb81c09c27eb81c0a227db81c0a727d381c0ad27c381c0b227b381c0b8279b81c0bf278381c0c6275b81c0d0200000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join (Segment.join b5c0 b5c64 (by decide) (by decide)) (Segment.join b5c128 b5c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b6 : Box := ⟨16,24,272,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 64 8124 :=
  Segment.checked (readColumns 64 0x288f41a0be867b0019c420663121000000000075381c0d827ab81c0cf27e381c0ca280b81c0c6283b81c0c4285b81c0c2288381c0c128a381c0bf28cb81c0be28f381c0bd291381c0bc293b81c0bc296381c0bb298b81c0ba29b381c0ba29db81c0b92a0381c0b82a2b81c0b72a5381c0b62a7b81c0b52a9b81c0b42ac381c0b32ae381c0b12b0381c0b02b2381c0af2b4381c0ad2b5b81c0ad2b7381c0ac2b8b81c0ab2ba381c0aa2bbb81c0aa2bd381c0a92be381c0a92bfb81c0a92c0b81c0a92c1b81c0aa2c2b81c0aa2c3b81c0ab2c4b81c0ad2c5b81c0ae2c6b81c0b02c7381c0b22c8381c0b42c8b81c0b72c9381c0ba2c9b81c0be2ca381c0c22cab81c0c72cb381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c64 : Segment b6 64 128 5797 :=
  Segment.checked (readColumns 64 0x86b81c0b3286b81c0b1286381c0af285b81c0ad284b81c0ac284381c0ab283381c0a9282b81c0a8281b81c0a7280b81c0a6280381c0a527f381c0a427db81c0a327cb81c0a327bb81c0a227a381c0a2279381c0a2277b81c0a2276381c0a1274b81c0a1273b81c0a2272381c0a22702885b8a316ba8c59ea416329057ea6176b81c0dd27cb81c0da281381c0d7284b81c0d4287b81c0d128ab81c0cf28d381c0cd28fb81c0cb291b81c0c9294381c0c7295b81c0c6297b81c0c5299b81c0c529b381c0c429cb81c0c429db81c0c429f381c0c52a0381c0c52a1b81c0c62a2b81c0c72a3381c0c82a4381c0c92a4b81c0cb2a5b81c0cc2a6381c0ce2a6b81c0d02a6b81c0d22a6b81c0d42a6b81c0d62a6b81c0d82a6b81c0db2a6381c0dd2a5b80694e41a43a468cee1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 192 3248 :=
  Segment.checked (readColumns 64 0x2630a197c2865b0a19542c6510c192c346450e18f444400017c9d16425c59e9416a2485b29116f2405c090171381c090271b81c090272b81c091273381c092273b81c093274381c094274381c096274b81c098275381c09a275381c09d275381c09f275b81c0a2275b81c0a6275381c0a9275381c0ad275381c0b2274b81c0b7274381c0bc273b81c0c2272b81c0ca271381c0d4200007c3d8602ea18239460ee1184381c0de285381c0db285b81c0d8286381c0d5286b81c0d2286b81c0cf287381c0cc287381c0c9287b81c0c7287b81c0c4287b81c0c1287b81c0bf287b81c0bc287381c0ba287381c0b8287381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c192 : Segment b6 192 256 9732 :=
  Segment.checked (readColumns 64 0x76b81c02a271b81b6292700a45d4e0700a49e2e0700a49eee0700a49f8e0700a8a02e0700a8a0ae0700aca12e0700b0a1ae0700b0a22e0700b8a26e0700bca2ce0700c0a32e0700c8a36e0700cca3ae0700d4a3ee0700dca40e0700e4a44e0700eca46e0700f4a48e0700fca48e070108a4ae070110a4ae07011ca4ae070128a4ae070134a48e070140a44e07014ca40e070158a3ce070168a38e070178a34e070188a2ee070198a2ae0701a8a24e0701b8a20e0701cca1ce0701dca16e0701f0a12e070204a0ee070214a0ae070228a06e07023ca02e0702549fee0702689fae07027c9f6e0702949f2e0702ac9eee0702c49e8e0702e09e2e0702fca6f2e76b81c0c839ec8dcce070354e7d1b19f46067b1519e44c6771119d43c6710d19bc3066d0b19a42c6650a1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join (Segment.join b6c0 b6c64 (by decide) (by decide)) (Segment.join b6c128 b6c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b7 : Box := ⟨16,24,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 64 8229 :=
  Segment.checked (readColumns 64 0x28af51a13ec67d0219cc28665141000000000075b81c0d727b381c0ce27eb81c0c9281381c0c5284381c0c3286381c0c1288b81c0bf28b381c0be28d381c0bc28fb81c0bb292381c0bb294381c0ba296b81c0b9299381c0b929bb81c0b829e381c0b72a1381c0b72a3b81c0b62a6381c0b52a8b81c0b42aab81c0b32ad381c0b22af381c0b12b1381c0b02b3381c0af2b5381c0ae2b6b81c0ad2b8381c0ac2b9b81c0ac2bb381c0ab2bcb81c0ab2be381c0aa2bfb81c0aa2c0b81c0aa2c1b81c0aa2c3381c0ab2c4381c0ab2c5381c0ac2c6381c0ad2c6b81c0af2c7b81c0b02c8b81c0b22c9381c0b52c9b81c0b72cab81c0bb2cb381c0be2cbb81c0c22cbb81c0c72cc381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c64 : Segment b7 64 128 5593 :=
  Segment.checked (readColumns 64 0x212e0702dca12e0702d4a10e0702cca0ee0702c4a0ae0702c0a08e0702b8a06e0702b4a02e0702b0a00e0702ac9fce0702a49f8e0702a09f4e0702a09f0e07029c9ece07029c9e8e0702989e2e0702989dee0702989d8e0702949d2e0702949cee0702989c8e0702989c0a616f2985b2a7169aa0596a91612a8572ad177381c0dd27d381c0da281381c0d7285381c0d4288381c0d228b381c0d028db81c0cd290381c0cc292381c0ca294b81c0c9296b81c0c7298381c0c629a381c0c629bb81c0c529d381c0c529eb81c0c529fb81c0c62a1381c0c62a2381c0c72a3381c0c82a4381c0c92a4b81c0ca2a5b81c0cb2a6381c0cd2a6b81c0cf2a7381c0d02a7381c0d22a7b81c0d52a7b81c0d72a7381c0d92a7381c0dc2a6b81c0de2a6384696e61a4bac68ef01) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 192 3061 :=
  Segment.checked (readColumns 64 0x2610d197c3465b0d195c346510e19343c6471018fc48400017c9b163a5459c9216a2405b28f16ea385c08e171381c08e271b81c08f272381c08f272b81c090273381c091273b81c093274381c095274b81c097274b81c099275381c09b275381c09e275381c0a1275381c0a5275381c0a8275381c0ac274b81c0b1274b81c0b6274381c0bb273b81c0c2272b81c0c9271b81c0d420000007dbb05fee6181388608e0182b81c0dc283381c0d9283b81c0d6284381c0d3284b81c0d0284b81c0cd285381c0cb285381c0c8285381c0c5285381c0c3285381c0c0285381c0be285381c0bb285381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c192 : Segment b7 192 256 9730 :=
  Segment.checked (readColumns 64 0x1dae07009c9c6e06d89c9c027175381c027278b81c02727bb81c02727e381c027280b81c028282b81c029284b81c029286b81c02a288381c02b289b81c02c28b381c02e28c381c02f28d381c03128e381c03328f381c03428fb81c036290381c039290b81c03b291381c03d291381c040291b81c042291b81c045291b81c048291381c04b291381c04e290381c05128f381c05428e381c05828d381c05c28c381c06028b381c06428a381c068289381c06c288381c071287381c076286381c07a285381c07f284381c084283381c089282381c08e281381c093280381c09927f381c09e27e381c0a427d381c0aa27c381c0b027ab81c0b7279381c0be277381c0c729cca5cce070354e792019e4706771a19d45c6731519c44c66f1119b44066b0f19a4386650e1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join (Segment.join b7c0 b7c64 (by decide) (by decide)) (Segment.join b7c128 b7c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b8 : Box := ⟨16,24,288,304,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 64 7604 :=
  Segment.checked (readColumns 64 0x28ee91a2bb8684f419f3ec67503199c306491f10000000074381c0d8278b81c0d027b381c0cc27db81c0c927fb81c0c7281b81c0c5283b81c0c4285381c0c3287381c0c2289381c0c228b381c0c128d381c0c128f381c0c0291381c0c0293b81c0c0296381c0bf299381c0be29bb81c0be29eb81c0bd2a1b81c0bc2a4381c0bb2a6b81c0ba2a9381c0b92abb81c0b82adb81c0b62afb81c0b52b1b81c0b42b3381c0b32b4b81c0b22b6381c0b12b7b81c0b02b9381c0b02bab81c0af2bbb81c0af2bd381c0ae2be381c0ae2bf381c0af2c0b81c0af2c1b81c0b02c2381c0b12c3381c0b32c4381c0b42c4b81c0b62c5b81c0b92c6381c0bc2c6b81c0bf2c7381c0c32c7b81c0c72c8381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c64 : Segment b8 64 128 6121 :=
  Segment.checked (readColumns 64 0x87381c0b2287381c0b0286b81c0ae286381c0ac285b81c0ab285381c0a9284381c0a8283b81c0a6282b81c0a5282381c0a4281381c0a3280381c0a227f381c0a127e381c0a027d381c09f27c381c09e27ab81c09e279b81c09e278381c09e276b81c09d275381c09d273b81c09e272381c09e2702785b69e169a7c5909f160a805d8e07037968a537c381c0da280381c0d7284381c0d4287381c0d128a381c0cd28cb81c0cb28f381c0c8291381c0c6293381c0c3295381c0c2297381c0c1298b81c0c029a381c0bf29bb81c0bf29d381c0bf29eb81c0bf29fb81c0bf2a1381c0c02a2381c0c12a3381c0c22a3b81c0c32a4b81c0c52a5381c0c62a5b81c0c82a6b81c0ca2a6b81c0cc2a7381c0ce2a7381c0d12a7381c0d32a7381c0d52a6b81c0d82a6381c0da2a5b81c0dd2a5380692e41) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 192 3200 :=
  Segment.checked (readColumns 64 0x272fb19c3e866cfa19a3e8664f9198be465efa196be8654fb1943ec64cfc191bf4640ff18e40862d0815f29c594a01692745b09b16ea685c09a1702645c4e0702689c6e0702689c8e07026c9cae0702749cae0702789cce0702809cee0702889cee0702949cee0702a09d0e0702ac9d0e0702b89d0e0702c89d0e0702d89cee0702e89cee0702fc9cce0703149c8e0703309c4e0703588000001f4ea17fb90604e0182b81c0dc283b81c0d9284381c0d6285381c0d3285b81c0d0286381c0cd286b81c0ca286b81c0c7287381c0c4287381c0c2287381c0bf287b81c0bc287b81c0ba287b81c0b7287b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c192 : Segment b8 192 256 9660 :=
  Segment.checked (readColumns 64 0x76b81c030271b81b62f2700bc5d4e0700bc9e2e0700bc9eee0700bc9f8e0700bca00e0700c0a08e0700c0a10e0700c4a18e0700c8a1ee0700cca26e0700d0a2ce0700d4a32e0700d8a36e0700e0a3ae0700e4a3ee0700eca42e0700f4a44e0700fca48e070104a4ae07010ca4ae070118a4ce070120a4ce07012ca4ce070138a4ce070144a4ce070150a48e07015ca44e070168a40e070178a3ce070188a36e070198a30e0701a8a2ae0701b8a26e0701c8a20e0701dca1ae0701eca14e070200a10e070214a0ae070228a06e070238a00e07024c9fce0702649f8e0702789f2e07028c9eee0702a49eae0702b89e4e0702d09e0e0702ec9dae070308a7d2a75381c0ca3a0c81c8e070358e87181a1c50685101a0c30683081a041467f0319f40467aff19e3f4674fc1) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join (Segment.join b8c0 b8c64 (by decide) (by decide)) (Segment.join b8c128 b8c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b9 : Box := ⟨16,24,304,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 64 7597 :=
  Segment.checked (readColumns 64 0x29ae11a6398694eb1a3bc0688f61a0bf46790519b4386531e100000073b81c0d7277b81c0cf27a381c0ca27cb81c0c727eb81c0c4280381c0c2282381c0c1283b81c0c0285381c0bf287381c0bf288b81c0be28a381c0be28c381c0be28e381c0be290381c0bf292b81c0bf295381c0be298381c0be29bb81c0be29eb81c0be2a1b81c0bd2a4b81c0bd2a7381c0bc2a9b81c0bb2ac381c0ba2ae381c0b92b0381c0b92b1b81c0b82b3b81c0b72b5381c0b62b6b81c0b52b8381c0b52b9381c0b42bab81c0b42bc381c0b32bd381c0b32be381c0b32bf381c0b32c0b81c0b32c1381c0b42c2381c0b52c3381c0b72c4381c0b92c4b81c0bb2c5381c0bd2c5b81c0c02c6b81c0c42c7381c0c82c7381c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c64 : Segment b9 64 128 6312 :=
  Segment.checked (readColumns 64 0x85381c0b6285381c0b3285381c0b1284b81c0af284381c0ad283b81c0ac283381c0aa282b81c0a9281b81c0a7281381c0a6280381c0a427fb81c0a327eb81c0a227db81c0a127cb81c0a027bb81c09f27ab81c09e279b81c09e278381c09d277381c09c275b81c09c274381c09c272381c09c2702705b89c16a2705949c1612745d8e0703796ea037c381c0da280b81c0d6284381c0d3287381c0cf28a381c0cc28d381c0c928f381c0c5291b81c0c2293b81c0c0295b81c0be297b81c0bc299381c0bb29b381c0ba29cb81c0ba29e381c0ba29fb81c0ba2a0b81c0ba2a2381c0bb2a3381c0bc2a4381c0bd2a5381c0be2a5b81c0c02a6b81c0c12a7381c0c32a7b81c0c52a8381c0c72a8b81c0c92a8b81c0cc2a8b81c0ce2a9381c0d12a8b81c0d32a8b81c0d62a8381c0d82a8381c0db2a7b81c0de2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 192 3206 :=
  Segment.checked (readColumns 64 0xa1bc0682ef1a03b867ced19ebb4676ec19cbb0670ec19b3b0668ec1993b0660ed1973b4658ee194bbc64eef191bc4640f418dbe17cab28abf994a5269a885b4a016fa805c0a01702805c0a1171381c0a2271b81c0a4271b81c0a6272381c0a8272381c0aa272b81c0ad272b81c0b0273381c0b4273381c0b8273381c0bc273381c0c1272b81c0c6272381c0cd271381c0d620000000007ab9c5f4e117eb81c0dd280381c0da281381c0d7282381c0d3282b81c0d0283381c0cd283b81c0ca284381c0c7284b81c0c4285381c0c1285381c0be285381c0bb285b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c192 : Segment b9 192 256 10027 :=
  Segment.checked (readColumns 64 0x76b81c031271b81b6302700c05d4e0700c09e2e0700c09ece0700c09f6e0700c09fee0700c0a08e0700c4a0ee0700c8a16e0700c8a1ce0700cca24e0700d0a2ae0700d4a30e0700dca34e0700e0a3ae0700e4a40e0700eca44e0700f4a48e0700fca4ae070104a4ee07010ca50e070114a50e070120a52e070128a52e070134a54e070140a52e07014ca50e070158a4ee070168a4ae070174a44e070184a3ee070194a38e0701a0a32e0701b4a2ce0701c4a26e0701d4a20e0701e8a1ae0701f8a14e07020ca0ee070220a0ae070234a04e0702489fee07025c9fae0702709f4e0702849f0e07029c9eae0702b49e6e0702cca853278381c0ba3a34a9dae070304e932275381c0ca3a5469c8e070358e97121a5c34695081a5410693001a4bf0690f91a3bdc68cf51a2bcc688f11) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join (Segment.join b9c0 b9c64 (by decide) (by decide)) (Segment.join b9c128 b9c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b10 : Box := ⟨16,24,288,304,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 64 7804 :=
  Segment.checked (readColumns 64 0xa4bb468ef21a23e0680ff19dc1c66912100000000074b81c0d8279381c0cf27c381c0ca27eb81c0c7280b81c0c4282b81c0c2284b81c0c1286b81c0c0288b81c0bf28ab81c0be28cb81c0bd28eb81c0bd290b81c0bd292b81c0bc295381c0bc297b81c0bc29ab81c0bb29db81c0bb2a0381c0ba2a3381c0ba2a6381c0b92a8b81c0b92ab381c0b82adb81c0b72afb81c0b62b1b81c0b52b3b81c0b42b5381c0b42b7381c0b32b8b81c0b22ba381c0b22bbb81c0b12bcb81c0b12be381c0b12bfb81c0b02c0b81c0b02c1b81c0b12c2b81c0b12c3b81c0b22c4b81c0b32c5b81c0b42c6b81c0b52c7381c0b72c8381c0ba2c8b81c0bc2c9381c0bf2c9b81c0c32ca381c0c72cab81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c64 : Segment b10 64 128 5687 :=
  Segment.checked (readColumns 64 0x20ce0702e8a0ce0702e0a0ae0702d8a08e0702d0a06e0702c8a04e0702c4a02e0702bca00e0702b89fce0702b49fae0702ac9f6e0702a89f4e0702a49f0e0702a09ece07029c9e8e0702989e4e0702989e0e0702949dae0702949d6e0702949d0e0702949cae0702949c4e0702989bea616d29c5a8a81652a4580aa15aabc5dae0703749f2e070368a02e07035ca12e070350a1ee070344a2ae07033ca34e070330a3ee070328a48e070320a50e070318a58e070314a60e070310a66e07030ca6ee070308a74e070308a7ae070308a7ee070308a84e070308a88e07030ca8ce070310a90e070314a94e070318a98e07031ca9ae070324a9ce070328a9ee070330aa0e070338aa0e070340aa0e070348aa0e070354aa0e07035caa0e070368a9ee070370a9ce01a6b8c696e81) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 192 2878 :=
  Segment.checked (readColumns 64 0x2730119c40066eff19abf8668fe1993f8660fd197bf465afd195bf4652fe193bf8648ff190c0463d0418bc2982a12652705a49916ba5c5b8961702585c096171381c097271b81c097271b81c098272381c09a272b81c09c272b81c09e273381c0a0273b81c0a3273b81c0a5273b81c0a9273b81c0ac274381c0b0273b81c0b4273b81c0b9273b81c0be273381c0c4272b81c0cb271381c0d5200000000007bb945f6e017eb81c0dd27fb81c0d9280b81c0d6281381c0d3281b81c0d0282381c0cd282381c0ca282b81c0c7282b81c0c4283381c0c2283381c0bf283381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c192 : Segment b10 192 256 9653 :=
  Segment.checked (readColumns 64 0x1dae0700ac9c6e06d8a89c02a175381c02a278b81c02a27b381c02a27db81c02a280381c02b282381c02b284381c02c285b81c02d287b81c02e289381c02f28ab81c03028bb81c03228d381c03328e381c03528eb81c03728fb81c039290381c03b290b81c03d290b81c03f291381c042291381c044291381c047291381c04a291381c04d290b81c050290381c05328f381c05728e381c05a28d381c05e28c381c06228ab81c066289b81c06b288b81c06f287381c074286381c078285381c07d284381c082283381c087281b81c08c280b81c09127fb81c09627eb81c09c27db81c0a127cb81c0a727bb81c0ad27a381c0b3279381c0b9277b81c0c1275b81c0c929dcadcae070358e7f211a047067f1819fc5067f1019f43467d0a19ec206790619dc10675021) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join (Segment.join b10c0 b10c64 (by decide) (by decide)) (Segment.join b10c128 b10c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)

def b11 : Box := ⟨16,24,304,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 64 7800 :=
  Segment.checked (readColumns 64 0xa839469cea1a63bc692f51a33ec6850219ec2866d141000000074381c0d7278b81c0ce27b381c0c827db81c0c527fb81c0c2281b81c0bf283381c0be285381c0bc286b81c0bb288b81c0bb28a381c0ba28c381c0ba28db81c0ba28fb81c0ba292381c0bb294381c0bb297381c0bb29a381c0bb29d381c0bb2a0b81c0bb2a3b81c0bb2a6b81c0ba2a9381c0ba2abb81c0ba2ae381c0b92b0381c0b92b2381c0b82b4381c0b82b5b81c0b72b7381c0b72b8b81c0b62ba381c0b62bbb81c0b52bd381c0b52be381c0b52bfb81c0b42c0b81c0b42c1b81c0b52c2b81c0b52c3b81c0b62c4b81c0b72c5b81c0b82c6381c0b92c7381c0bb2c7b81c0be2c8381c0c12c9381c0c42c9381c0c82c9b81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c64 : Segment b11 64 128 5861 :=
  Segment.checked (readColumns 64 0x202e0702f8a02e0702f0a02e0702e4a02e0702dca00e0702d89fee0702d09fce0702c89fae0702c09f8e0702bc9f6e0702b49f2e0702b09f0e0702ac9eee0702a89eae0702a49e6e0702a09e2e07029c9dee0702989dae0702949d6e0702909d2e0702909cce0702909c6e0702909c0a416e2905aca5166294586a615d2a05dae0703749f2e070368a04e07035ca12e070350a20e070344a2ce070338a36e07032ca40e070320a4ae070318a52e07030ca5ae070304a62e070300a6ae0702fca70e0702f8a76e0702f4a7ce0702f4a82e0702f4a88e0702f8a8ce0702f8a90e0702fca94e070300a98e070304a9ce070308a9ee070310aa2e070314aa4e07031caa6e070324aa6e070330aa8e070338aa8e070340aa8e07034caa8e070354aa6e070360aa6e07036caa4e070374aa2e01) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 192 2930 :=
  Segment.checked (readColumns 64 0xa1bd8684f41a0bcc680f219f3c467af119dbc0674f019c3bc66cef19abbc666ef198bbc65eef196bc0654f0193bc4648f3190bd986a428e3e998a028bc05a89e26d2705bc9c1702705c09d1702785c4e07027c9c4e0702849c6e07028c9c8e0702949c8e0702a09cae0702ac9cae0702b89cce0702c89cce0702d89cce0702e89cce0702fc9cce0703149cae0703309c6e070358800000000000001e4e117b381c0dc27cb81c0d827db81c0d527e381c0d127f381c0ce27fb81c0ca280381c0c7280b81c0c4280b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c192 : Segment b11 192 256 10006 :=
  Segment.checked (readColumns 64 0x1dae0700b09c4e06d8ac9c02b175381c02b278381c02b27b381c02b27db81c02b27fb81c02c281b81c02c283b81c02d285381c02e286b81c02e288b81c02f289b81c03128b381c03228cb81c03328db81c03528f381c037290381c038290b81c03a291b81c03d291b81c03f292381c041292b81c044292b81c046292b81c049292b81c04c292381c04f291b81c052290b81c05628fb81c05928eb81c05d28db81c06128cb81c06528b381c06928a381c06e288b81c072287b81c077286381c07b285381c080283b81c085282b81c08a281381c08f280381c09527f381c09a27e381c0a027cb81c0a527bb81c0ab27a381c0b2279381c0b829f4d9dee070300e8b2a75b81c0c93a4485cae070358e93181a4c506930f1a4c2c691071a440c68f001a3bf468cfb1a2be4688f71) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join (Segment.join b11c0 b11c64 (by decide) (by decide)) (Segment.join b11c128 b11c192 (by decide) (by decide)) (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨16,24,256,320,81920,98304⟩ := (cutB 288 (cutF 90112 (cutB 272 (cutA 20 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutB 272 (cutA 20 b4_ok b5_ok) (cutF 94208 b6_ok b7_ok))) (cutF 90112 (cutB 304 b8_ok b9_ok) (cutB 304 b10_ok b11_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
