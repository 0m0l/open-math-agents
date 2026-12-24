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
def b0 : Box := ⟨24,28,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13752 :=
  Segment.checked (readColumns 128 0x89b81c0ae289381c0ac288b81c0ab288381c0a9287b81c0a7286b81c0a6286381c0a5285381c0a4284381c0a3283381c0a2282381c0a1281381c0a0280381c0a027f381c09f27db81c09f27cb81c09f27b381c09e27a381c09e278b81c09e277381c09e275b81c09e274b81c09f273381c09f271b81c0a026fa805b6a116a288594a3172b8180a527a381c0da27eb81c0d7282381c0d4285b81c0d1288b81c0cf28b381c0cc28db81c0ca28fb81c0c9291b81c0c7293b81c0c6295b81c0c5297381c0c5298b81c0c429a381c0c429bb81c0c529cb81c0c529e381c0c629f381c0c72a0381c0c72a1381c0c92a1b81c0ca2a2b81c0cb2a3381c0cd2a3b81c0ce2a4381c0d02a4381c0d22a4381c0d42a4381c0d62a4381c0d82a4381c0db2a3b81c0dd2a3380688e41a13a4680ef19ebd4674fb19ac0c65b0e100000000000078381c0d427bb81c0cf27e381c0cc280b81c0ca283381c0c8285b81c0c7287b81c0c5289b81c0c428c381c0c328eb81c0c2290b81c0c1293381c0bf295b81c0be298381c0bd29ab81c0bc29d381c0ba29fb81c0b92a2381c0b72a4381c0b52a6b81c0b32a9381c0b22ab381c0b02ad381c0ae2af381c0ac2b1381c0aa2b3381c0a82b4b81c0a72b6381c0a62b7b81c0a52b9381c0a42bab81c0a32bbb81c0a32bd381c0a32be381c0a32bfb81c0a32c0b81c0a42c1b81c0a52c2b81c0a72c3b81c0a82c4381c0aa2c5381c0ac2c5b81c0af2c6b81c0b22c7381c0b52c7b81c0b92c8381c0bd2c8b81c0c12c8b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12796 :=
  Segment.checked (readColumns 128 0x1e8e0700b89d8e0700b89b82d174381c02d278381c02d27b381c02e27db81c02e280381c02e282b81c02f284b81c030286381c030287b81c031289381c03328ab81c03428c381c03528d381c03728e381c03828f381c03a28fb81c03c290381c03e290b81c040291381c043291b81c045291b81c047291b81c04a291b81c04d291381c050290b81c053290381c05628f381c05928e381c05d28d381c06128bb81c06428ab81c068289381c06d288381c071287381c075285b81c07a284b81c07e283b81c083282b81c088281b81c08d280b81c09227fb81c09727eb81c09c27db81c0a127d381c0a727c381c0ac27b381c0b127a381c0b7279381c0be278381c0c4276381c0cd271b81c0db200000000000000000000060280592991682585ae9316e2445c090171381c08f272381c08f273381c08f274381c08f274b81c090275381c091276381c092276b81c093277381c095277381c097277b81c099278381c09b278381c09e278381c0a1278381c0a4278381c0a7277b81c0ab277381c0af276b81c0b3276381c0b8275381c0be274381c0c4272b81c0cc271381c0d82853e861aef187b9c620e2189381c0de289b81c0db28a381c0d828ab81c0d528ab81c0d328b381c0d028b381c0cd28bb81c0ca28bb81c0c828bb81c0c528bb81c0c228bb81c0c028bb81c0bd28bb81c0bb28b381c0b928b381c0b628ab81c0b428ab81c0b228a381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨28,32,256,272,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13801 :=
  Segment.checked (readColumns 128 0x89b81c0af289381c0ad288b81c0ab288381c0a9287b81c0a8286b81c0a6286381c0a5285381c0a4284b81c0a3283b81c0a2282b81c0a1281b81c0a0280381c0a027f381c09f27e381c09f27cb81c09e27bb81c09e27a381c09e279381c09e277b81c09e276381c09e275381c09e273b81c09e272381c09f27027c5b8a016ba8459aa2162a8c5dee0703716ea837d381c0d8281381c0d5284b81c0d2287b81c0d028a381c0cd28cb81c0cb28f381c0c9291381c0c7293381c0c6295381c0c5296b81c0c4298381c0c429a381c0c429b381c0c429cb81c0c429e381c0c529f381c0c52a0381c0c62a1381c0c72a2381c0c92a2b81c0ca2a3381c0cb2a4381c0cd2a4b81c0ce2a4b81c0d02a5381c0d22a5381c0d42a5381c0d62a4b81c0d92a4b81c0db2a4381c0de2a3b8068ae51a1ba8682f019f3d8674fc19ac1465b1010000000000075b81c0d727a381c0d027d381c0cd27fb81c0ca282381c0c9284381c0c7286b81c0c6288b81c0c528ab81c0c328d381c0c228f381c0c1291b81c0c0294381c0bf296b81c0bd299381c0bc29bb81c0bb29e381c0b92a0b81c0b82a3381c0b62a5381c0b42a7b81c0b32aa381c0b12ac381c0af2ae381c0ad2b0381c0ab2b2381c0a92b3b81c0a82b5381c0a62b6b81c0a52b8381c0a42b9b81c0a42bb381c0a32bcb81c0a32bdb81c0a32beb81c0a32c0381c0a42c1381c0a52c2381c0a62c3381c0a82c3b81c0a92c4b81c0ab2c5381c0ae2c6381c0b02c6b81c0b42c7381c0b72c7b81c0bb2c8381c0bf2c8b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12750 :=
  Segment.checked (readColumns 128 0x1ece0700bc9e0e0700b89cce070355aaca652d16887438b99c6e0700b49d8e0700b49e6e0700b89f2e0700b89fce0700b8a04e0700bca0ee0700bca14e0700c0a1ce0700c4a22e0700c8a28e0700cca2ee0700d4a32e0700d8a36e0700e0a3ae0700e4a3ee0700eca40e0700f4a42e0700fca44e070104a46e070110a46e070118a46e070124a46e07012ca44e070138a44e070144a42e070150a3ee070160a3ae07016ca36e07017ca30e070188a2ce070198a28e0701a8a22e0701bca1ee0701cca18e0701e0a14e0701f0a10e070204a0ce070218a08e07022ca04e07023ca00e0702549fce0702689f8e07027c9f4e0702909f2e0702a49eee0702bc9eae0702d49e6e0702ec9e2e0703049dae0703249d0e07034c8000000000000000000000182a01652685a29716ba505ba921702445c6e0702449cae0702449cce0702449d0e0702449d2e0702489d4e07024c9d8e0702509dae0702549dce07025c9dce0702649dee07026c9dee0702789e0e0702809e0e07028c9dee0702989dee0702a89dce0702b89dae0702c89d8e0702dc9d4e0702f09d2e0703089cce0703249c8e070348a0d00185bd061ae9187b8c620e0189381c0dc289b81c0d928a381c0d728a381c0d428ab81c0d128ab81c0ce28b381c0cb28b381c0c928b381c0c628b381c0c328b381c0c128b381c0be28b381c0bc28b381c0ba28ab81c0b728ab81c0b528a381c0b328a381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨24,32,272,288,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14208 :=
  Segment.checked (readColumns 128 0x8a381c0ae289b81c0ac289381c0aa288b81c0a8288381c0a6287b81c0a5286b81c0a3286381c0a2285381c0a1284381c09f283381c09e282b81c09d281b81c09c280381c09b27f381c09b27db81c09a27cb81c09a27b381c09a279b81c099278381c099276b81c099275381c099273b81c099272381c09a2702685b69a169a6c5949b161a705e0e070375709f37db81c0d95629ce06e070358a14e07034ca20e070340a2ae070334a34e070328a3ee070320a46e070314a4ee070310a56e070308a5ee070304a64e070300a6ae070300a70e070300a76e070300a7ae070300a80e070304a84e070308a88e07030ca8ce070310a8ee070318a92e07031ca94e070324a96e070328a98e070330a9ae07033ca9ae070344a9ae07034ca9ae070354a98e070360a98e070368a96e070374a94e01a4b8c68ee81a2bb4686f219fbe0678ff19bc1866110100000000076381c0d627ab81c0cf27db81c0cb280381c0c8282381c0c6284b81c0c4286b81c0c3288b81c0c228b381c0c128d381c0c028fb81c0bf291b81c0bf294381c0be296b81c0bd299381c0bc29bb81c0bb29e381c0ba2a0b81c0b92a3381c0b82a5381c0b62a7b81c0b52a9b81c0b32ac381c0b22ae381c0b02b0381c0ae2b1b81c0ad2b3b81c0ab2b5381c0aa2b6b81c0a92b7b81c0a92b9381c0a82bab81c0a72bbb81c0a72bd381c0a72be381c0a82bf381c0a82c0381c0a92c1381c0aa2c2381c0ab2c3381c0ad2c4381c0af2c4b81c0b12c5b81c0b42c6381c0b72c6b81c0ba2c7381c0be2c7b81c0c22c8381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13353 :=
  Segment.checked (readColumns 128 0x1e6e0700bc9d8e070221102f36d0b85c4e0700b89d8e0700b89e4e0700b89f0e0700b89fae0700bca02e0700bca0ce0700c0a14e0700c4a1ce0700c4a22e0700c8a2ae0700d0a30e0700d4a34e0700d8a3ae0700e0a3ee0700e8a42e0700eca46e0700f4a48e0700fca4ce070104a4ee070110a50e070118a52e070120a52e07012ca54e070138a54e070144a54e070150a50e07015ca4ce070168a48e070178a42e070184a3ce070194a36e0701a4a2ee0701b4a28e0701c8a22e0701d8a1ce0701e8a16e0701fca12e070210a0ce070220a08e070234a02e0702489fee07025c9fae0702749f6e0702889f0e07029c9ece0702b49e8e0702cca733178b81c0ba39f49ddce070308e812075381c0cb3a0c61c4e070368e85111a0c386810c19f42467b0719e4146750419cc0c66f0219b4046690119940466101196c086570319441064b0519141c63f0918d434400017ea41652745a29a16ba605b8971702585c4e0702589c6e0702589c8e0702589cae07025c9cce0702609cee0702649d0e07026c9d2e0702749d2e07027c9d4e0702849d4e0702909d6e0702989d6e0702a89d4e0702b49d4e0702c49d2e0702d49d2e0702e89cee0702fc9cce0703149c8e0703349c0d8100813dc60eeb185390618e0187381c0dd287b81c0da288381c0d7288b81c0d4289381c0d1289b81c0ce28a381c0cb28a381c0c828ab81c0c528ab81c0c228ab81c0bf28ab81c0bd28ab81c0ba28ab81c0b828ab81c0b528ab81c0b328a381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨24,32,272,288,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14095 :=
  Segment.checked (readColumns 128 0x220e0702c4a1ee0702bca1ee0702b4a1ce0702aca1ae0702a4a16e0702a0a14e07029ca10e070294a0ee070290a0ae07028ca06e070288a04e070284a00e0702809fae07027c9f6e0702789f2e0702789ece0702749e6e0702749e2e0702749dce0702749d6e0702749d0e0702749cae0702749c4e0702749bc9e16c2785a09e16427c580a0178381c0dd5a294df6e070364a06e070358a14e07034ca20e070340a2ce070338a36e07032ca40e070324a48e07031ca50e070314a58e070310a60e07030ca66e070308a6ce070308a72e070308a78e070308a7ee070308a82e07030ca86e07030ca8ae070310a8ee070318a92e07031ca94e070320a96e070328a9ae07032ca9ae070334a9ce07033ca9ce070348a9ce070350a9ce070358a9ce070364a9ae07036ca9ae070378a96e01a5394690e91a33bc688f41a0be867b0119c42066113100000000076b81c0d527ab81c0ce27e381c0ca280b81c0c7282b81c0c5285381c0c3287381c0c1289b81c0c028bb81c0bf28e381c0be290381c0be292b81c0bd294b81c0bc297381c0bb299b81c0bb29c381c0ba29eb81c0b92a1b81c0b82a3b81c0b72a6381c0b62a8b81c0b42aab81c0b32ad381c0b22af381c0b02b1381c0af2b2b81c0ad2b4b81c0ac2b6381c0ab2b7b81c0aa2b9381c0aa2ba381c0a92bbb81c0a92bd381c0a82be381c0a82bf381c0a92c0b81c0a92c1b81c0aa2c2b81c0ab2c3b81c0ac2c4381c0ae2c5381c0b02c6381c0b22c6b81c0b42c7381c0b72c8381c0bb2c8b81c0be2c9381c0c22c9381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13174 :=
  Segment.checked (readColumns 128 0x1e6e0700b49d8e0702190c2c36d0b05c4e0700b09d6e0700b09e4e0700b09f0e0700b09fae0700b0a02e0700b4a0ae0700b4a14e0700b8a1ae0700bca22e0700c0a28e0700c4a2ee0700cca34e0700d0a38e0700d8a3ce0700dca40e0700e4a44e0700eca46e0700f4a48e0700fca4ae070104a4ce070110a4ee070118a4ee070124a4ee070130a4ee07013ca4ee070148a4ae070154a46e070160a42e070170a3ce070180a36e07018ca32e07019ca2ce0701b0a26e0701c0a20e0701d0a1ce0701e4a16e0701f4a12e070208a0ce07021ca08e070230a04e070244a00e0702589fce07026c9f8e0702849f2e0702989eee0702b09eae0702cc9e4e0702e4a752e77b81c0c139f491d6e070328e811c71381c0da3a04546811219fc3c67b0d19e42c6770919d41c6710619bc1466b05199c106650419841065b05195c146530619341c647091904286370d10000602845929b1682605ac9716da545c0951702505c6e0702509c8e0702549cae0702589cce07025c9cee0702609d0e0702649d0e07026c9d2e0702749d4e0702809d4e0702889d4e0702949d4e0702a49d4e0702b09d4e0702c09d2e0702d09d0e0702e49cee0702f89cce0703149c8e0703309c0d710007ebd0606e9183390612e0185381c0dd286381c0da286b81c0d7287381c0d4287b81c0d1287b81c0ce288381c0cb288b81c0c8288b81c0c5288b81c0c3288b81c0c0288b81c0bd288b81c0bb288b81c0b8288b81c0b6288b81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨24,28,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13537 :=
  Segment.checked (readColumns 128 0x86381c0b5285b81c0b3285381c0b1284b81c0b0283b81c0ae283381c0ad282b81c0ac281b81c0ab280b81c0aa280381c0a927f381c0a827e381c0a727cb81c0a727bb81c0a727ab81c0a6279b81c0a6278381c0a6277381c0a6275b81c0a6274b81c0a6273381c0a6272381c0a627029c5bca816d2a45a8aa1662ac584ad172b805e8e0703689fce07035ca0ce070350a18e070348a24e070340a2ee070338a38e070330a42e07032ca4ae070324a52e070320a5ae070320a60e07031ca68e07031ca6ee07031ca72e07031ca78e07031ca7ce070320a82e070324a86e070324a88e070328a8ce070330a8ee070334a92e070338a94e070340a96e070348a96e07034ca96e070354a96e07035ca96e070368a96e070370a94e01a4b8868ee71a33b0686f11a03dc67afe19c41866111100000000000078b81c0d227c381c0cd27f381c0ca281b81c0c7284381c0c5286b81c0c4288b81c0c228b381c0c128d381c0c028fb81c0bf292381c0be294381c0bd296b81c0bc299381c0ba29bb81c0b929eb81c0b82a1381c0b72a3b81c0b62a6381c0b42a8b81c0b32aab81c0b12ad381c0b02af381c0ae2b1381c0ad2b3381c0ab2b5381c0aa2b6b81c0a92b8381c0a82b9b81c0a72bb381c0a62bcb81c0a62be381c0a52bf381c0a52c0b81c0a52c1b81c0a62c2b81c0a62c4381c0a72c4b81c0a82c5b81c0a92c6b81c0ab2c7b81c0ad2c8381c0b02c8b81c0b22c9b81c0b52ca381c0b92cab81c0bd2cab81c0c12cb381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12637 :=
  Segment.checked (readColumns 128 0x7a381c029276381c085428a4db829174381c029277b81c02927ab81c02927db81c029280381c029282381c02a284381c02b286381c02c287b81c02d289381c02e28a381c02f28bb81c03128cb81c03228d381c03428e381c03628eb81c03828f381c03a28fb81c03c28fb81c03e290381c041290381c04328fb81c04628fb81c04928f381c04c28eb81c04f28e381c05228d381c05528cb81c05928bb81c05d28ab81c061289b81c065288b81c069287b81c06e286b81c072285b81c077284b81c07b284381c080283381c085282381c08a281381c08f280b81c09527fb81c09a27f381c09f27e381c0a427d381c0aa27cb81c0b027bb81c0b627a381c0bc278b81c0c3276b81c0cc272381c0da20000000000000000000005fa7059096167a485aa9016d2385be8d171381c08c272381c08c272b81c08c273b81c08d274381c08d275381c08e275b81c08f276381c091276b81c093276b81c095277381c097277381c099277b81c09c277b81c09f277b81c0a2277381c0a5277381c0a9276b81c0ad276381c0b2275b81c0b7275381c0bd274381c0c4273381c0cc271381c0d720081bc060ce8184b90614e0185b81c0dd286381c0db286b81c0d8287381c0d5287381c0d3287b81c0d0287b81c0ce287b81c0cb287b81c0c9287b81c0c6287b81c0c4287b81c0c2287b81c0bf287381c0bd287381c0bb286b81c0b9286b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨28,32,256,272,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13579 :=
  Segment.checked (readColumns 128 0x216e0702d4a16e0702d0a14e0702c8a12e0702c0a0ee0702bca0ce0702b4a0ae0702b0a06e0702aca04e0702a8a00e0702a49fce0702a09f8e07029c9f4e07029c9f0e0702989ece0702989e6e0702989e2e0702949dee0702949d8e0702949d4e0702949cee0702949cae0702989c4e0702989bea716daa05aca9167aa858aac15dabc5e0e07036c9f6e070360a06e070354a14e07034ca20e070340a2ce070338a36e070330a40e07032ca48e070328a50e070320a58e070320a5ee07031ca66e07031ca6ce070318a72e070318a78e07031ca7ce07031ca80e070320a86e070320a8ae070324a8ce070328a90e070330a92e070334a94e070338a96e070340a98e070348a9ae070350a9ae070358a9ae070360a98e070368a98e070374a96e01a538c690e81a3bb4688f21a0be467aff19c4206611310000000000076381c0d627ab81c0cf27e381c0cb280b81c0c8283381c0c6285381c0c4287b81c0c3289b81c0c128c381c0c028e381c0bf290b81c0be293381c0bd295381c0bc297b81c0bb29a381c0ba29cb81c0b929fb81c0b72a2381c0b62a4b81c0b52a7381c0b32a9b81c0b22abb81c0b12ae381c0af2b0381c0ae2b2381c0ac2b4381c0ab2b5b81c0aa2b7b81c0a92b9381c0a82bab81c0a72bc381c0a62bd381c0a62beb81c0a52bfb81c0a52c1381c0a52c2381c0a62c3381c0a72c4381c0a82c5381c0a92c6381c0aa2c7381c0ac2c7b81c0ae2c8b81c0b12c9381c0b42c9b81c0b72ca381c0bb2cab81c0bf2cb381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12609 :=
  Segment.checked (readColumns 128 0x1eee0700a89e0e0702150a29373381c0d56ab2994b359a150a29671b81c029276381c029279b81c02927c381c02927eb81c029281381c02a283381c02a285381c02b286b81c02c288381c02d289b81c02f28b381c03028c381c03128d381c03328db81c03528eb81c03728f381c03928fb81c03b28fb81c03d290381c03f290381c042290381c04428fb81c04728fb81c04a28f381c04d28eb81c05028db81c05428cb81c05728c381c05b28b381c05f28a381c063289381c067288381c06b287381c070286381c074285381c079284381c07e283b81c083282b81c088281b81c08d280b81c092280381c09727f381c09c27eb81c0a227db81c0a727cb81c0ad27bb81c0b327ab81c0b9279b81c0c0277b81c0c8274b81c0d320000000000000000000000602745929716824c5ac9116da3c5c08e171381c08e272381c08e272b81c08e273b81c08e274381c08f275381c090275b81c091276381c093276381c095276b81c097277381c099277381c09b277381c09e277381c0a1277381c0a5277381c0a8276b81c0ac276381c0b1275b81c0b5275381c0bb274b81c0c1273b81c0c8272381c0d22007f3d8608eb183b94612e1185381c0de285b81c0dc286381c0d9286b81c0d6286b81c0d4287381c0d1287381c0cf287381c0cc287381c0ca287381c0c7287381c0c5287381c0c2287381c0c0287381c0be286b81c0bc286b81c0b9286381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨24,32,272,288,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13985 :=
  Segment.checked (readColumns 128 0x218e0702d4a18e0702cca16e0702c0a14e0702bca12e0702b4a10e0702aca0ce0702a8a0ae0702a4a06e07029ca04e070298a00e0702949fce0702909f8e07028c9f4e0702889f0e0702889ece0702849e6e0702849e2e0702849dce0702849d6e0702849d0e0702849cae0702849c4e0702849bea116da885aaa216628c588a315e2945e0e0703709f6e070364a08e070358a16e07034ca22e070344a2ee070338a38e070330a42e070328a4ae070320a52e07031ca5ae070314a62e070310a68e070310a6ee07030ca74e07030ca7ae07030ca80e07030ca84e070310a8ae070314a8ee070318a90e07031ca94e070320a98e070324a9ae07032ca9ce070330a9ee070338a9ee070340aa0e07034caa0e070354aa0e07035ca9ee070364a9ee070370a9ce070378a9ae21a6398694eb1a43c068af61a13f067d0219cc2866315100000000076b81c0d527b381c0cd27e381c0c9281381c0c6283b81c0c3285b81c0c1288381c0c028a381c0bf28c381c0bd28eb81c0bc291381c0bc293381c0bb295b81c0ba298381c0ba29ab81c0b929d381c0b829fb81c0b82a2381c0b72a4b81c0b62a7381c0b52a9b81c0b42abb81c0b32ae381c0b12b0381c0b02b2381c0af2b4381c0ae2b5b81c0ad2b7381c0ac2b8b81c0ab2ba381c0ab2bbb81c0aa2bcb81c0aa2be381c0aa2bf381c0aa2c0b81c0aa2c1b81c0aa2c2b81c0ab2c3b81c0ac2c4b81c0ad2c5b81c0ae2c6381c0b02c7381c0b22c7b81c0b52c8b81c0b82c9381c0bb2c9b81c0be2ca381c0c22cab81c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12982 :=
  Segment.checked (readColumns 128 0x1e6e0700ac9d8e0702cd6685428a91b42a171381c029275b81c029279381c02927bb81c02a27e381c02a280b81c02a282b81c02b284b81c02c286b81c02d288b81c02e28a381c02f28b381c03028cb81c03228db81c03328eb81c03528fb81c037290381c039291381c03b291b81c03d292381c03f292381c042292b81c044292b81c047292b81c04a292b81c04d292381c050291381c053290381c05628f381c05a28e381c05e28cb81c06228bb81c06628ab81c06a289381c06e288381c073286b81c077285b81c07c284b81c081283b81c086282b81c08b281b81c090280b81c09527fb81c09a27eb81c0a027db81c0a527c381c0ab27b381c0b2279b81c0b9278381c0c029d4a9d8e070328e7d2071381c0da39fc6467d1619ec4c6791119dc3c6750d19cc2c6710a19b42466b08199c2066308197c1c65b08195c2065308193c246490a190c3063b0e100006027c5929916825c5ac9516da505be9317024c5c4e07024c9c8e07024c9cae0702509cce0702549cee0702589cee0702609d0e0702689d2e0702709d2e07027c9d2e0702849d4e0702909d4e0702a09d4e0702ac9d2e0702bc9d2e0702cc9d0e0702e09cee0702f89cce0703109c8e0703309c4e07035c800001feea18139060ae0183381c0dd284381c0da284b81c0d7285381c0d4285b81c0d1286381c0ce286381c0cc286b81c0c9286b81c0c6286b81c0c3286b81c0c1286b81c0be286b81c0bc286b81c0b9286b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨24,32,272,288,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13861 :=
  Segment.checked (readColumns 128 0x210e0702e0a10e0702d8a0ee0702d0a0ce0702c8a0ae0702c4a08e0702bca06e0702b8a02e0702b0a00e0702ac9fce0702a89f8e0702a49f6e0702a09f2e07029c9eee0702989eae0702989e4e0702949e0e0702949dae0702949d6e0702949d0e0702909cce0702949c6e0702949c0a516e2985aea6168a9c590a81602a4568af178b81c0dc27e381c0d9282381c0d6285b81c0d3289381c0d128c381c0cf28eb81c0cd291381c0cb293381c0c9295381c0c8297381c0c7299381c0c629ab81c0c529cb81c0c529e381c0c429f381c0c42a0b81c0c52a2381c0c52a3381c0c62a4381c0c72a5381c0c82a5b81c0c92a6b81c0ca2a7381c0cc2a7b81c0cd2a8381c0cf2a8b81c0d12a8b81c0d32a8b81c0d62a8b81c0d82a8b81c0da2a8381c0dd2a7b8069ce31a6ba0696ed1a4bc868ef71a1bf467f0419d43066517100000000076b81c0d427bb81c0cc27eb81c0c8281b81c0c4284381c0c2286381c0c0288b81c0be28ab81c0bd28d381c0bc28f381c0bb291b81c0ba294381c0b9296381c0b9298b81c0b829b381c0b729e381c0b72a0b81c0b62a3381c0b52a5b81c0b52a8381c0b42aab81c0b32acb81c0b22af381c0b12b1381c0b02b3381c0af2b5381c0ae2b6b81c0ad2b8381c0ad2b9b81c0ac2bb381c0ab2bcb81c0ab2be381c0ab2bf381c0ab2c0b81c0ab2c1b81c0ab2c2b81c0ab2c3b81c0ac2c4b81c0ad2c5b81c0ae2c6b81c0af2c7b81c0b12c8381c0b32c9381c0b52c9b81c0b82ca381c0bb2cab81c0be2cb381c0c32cbb81c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12792 :=
  Segment.checked (readColumns 128 0x1e6e0700a09d8e0702c96484420a11b427171381c027275b81c027279381c02727bb81c02727e381c028280b81c028282b81c029284b81c02a286b81c02a288381c02b289b81c02d28b381c02e28c381c02f28d381c03128e381c03328f381c03528fb81c037290381c039290b81c03b291381c03d291b81c040291b81c042291b81c045291b81c048291b81c04b291381c04e290381c05128f381c05528e381c05828d381c05c28c381c06028b381c06428a381c068289381c06d288381c071286b81c076285b81c07a284b81c07f283b81c084282b81c089281b81c08e281381c094280381c09927f381c09e27e381c0a427d381c0aa27bb81c0b127ab81c0b8278b81c0c0276b81c0c929dc95c6e070368e7b1e19e46c6791819dc546751319cc446710f19bc3866b0d19a4306670b198c2c65f0b196c2c6570b194c2c64f0b192c306450d18f43c63113100060274592981682545aa9316d2485be921702445c4e0702489c6e0702489c8e07024c9cae0702509cce0702549cee07025c9d0e0702649d0e07026c9d2e0702789d2e0702809d2e07028c9d2e07029c9d2e0702a89d2e0702b89d2e0702cc9d0e0702e09cee0702f49cce0703109cae0703309c4e07035c8000001f2ec17eb98600e2181381c0de281b81c0db282b81c0d8283381c0d5283381c0d3283b81c0d0284381c0cd284381c0ca284381c0c7284b81c0c5284b81c0c2284b81c0c0284b81c0bd284381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨24,32,288,304,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13748 :=
  Segment.checked (readColumns 128 0x86b81c0b4286381c0b2286381c0b0285b81c0ae285381c0ac284b81c0aa284381c0a9283b81c0a7282b81c0a6282381c0a5281381c0a3280381c0a227fb81c0a127eb81c0a027db81c09f27cb81c09f27bb81c09e27a381c09d279381c09d277b81c09d276381c09d274b81c09d273381c09d271b81c09d26fa745b29e16827858c9e15f2805dee07037560a637d381c0d9281381c0d6284b81c0d3288381c0d028ab81c0cd28d381c0ca28fb81c0c7292381c0c5294381c0c3296381c0c1297b81c0c0299b81c0bf29b381c0be29cb81c0be29e381c0be29fb81c0be2a0b81c0be2a2381c0bf2a3381c0c02a4381c0c12a4b81c0c22a5b81c0c42a6381c0c52a7381c0c72a7b81c0c92a7b81c0cb2a8381c0cd2a8381c0cf2a8381c0d22a8381c0d42a8381c0d62a7b81c0d92a7381c0db2a6b81c0de2a6384694e61a43ac68cf11a1bdc67efe19d4186671010000000075381c0d6278b81c0cf27bb81c0cb27db81c0c827fb81c0c6281b81c0c4283381c0c3285381c0c2286b81c0c1288b81c0c128a381c0c028c381c0c028e381c0c0290381c0bf292b81c0bf295381c0bf298381c0be29b381c0bd29db81c0bd2a0b81c0bc2a3b81c0bb2a6381c0ba2a8b81c0b92ab381c0b82ad381c0b72afb81c0b62b1381c0b52b2b81c0b42b4b81c0b32b6381c0b22b7b81c0b12b9381c0b02ba381c0b02bbb81c0af2bcb81c0af2be381c0af2bf381c0af2c0381c0b02c1381c0b02c2381c0b22c3381c0b32c3b81c0b52c4b81c0b72c5381c0b92c6381c0bc2c6b81c0c02c7381c0c32c7b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12866 :=
  Segment.checked (readColumns 128 0x1e6e0700c49d6e0702d16888440c11b430171381c02f275b81c02f278b81c02f27bb81c02f27e381c030280381c030282381c030284381c031286381c032287b81c033289381c03428b381c03528c381c03628db81c03828f381c03928fb81c03b290b81c03d291381c03f292381c041292b81c044292b81c046293381c049293381c04b293381c04e293381c051293381c054292381c057291381c05b290381c05e28eb81c06228db81c06628c381c06a28ab81c06e289381c072288381c077286b81c07b285381c080283b81c085282b81c08a281381c08f280381c09427f381c09927db81c09e27cb81c0a327bb81c0a927a381c0af279381c0b5278381c0bc276b81c0c329fc9dd2e070330e851e71381c0db3a1c58687121a14386850a1a0c186810319fc0467cff19ebf4678fb19dbe8672f919c3e066cf819abdc666f7198bdc65ef7196bdc656f8194be064ef91923e8644fb18fbf463500189c1c57eaa165a8c5a6a016ca785bc9d1702745c09d171381c09d271b81c09e272381c09f272381c0a1272b81c0a3273381c0a5273381c0a7273b81c0aa273b81c0ad273b81c0b0273b81c0b3273b81c0b7273b81c0bc273381c0c1272b81c0c7272381c0ce2703644000001eeea17eb8c600e0181b81c0dc282b81c0d9283381c0d6284381c0d3284b81c0d0285381c0cd285b81c0ca285b81c0c7286381c0c4286381c0c1286b81c0bf286b81c0bc286b81c0b9286b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨24,32,304,320,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13908 :=
  Segment.checked (readColumns 128 0x212e0702e0a10e0702d8a10e0702cca10e0702c4a0ee0702bca0ce0702b4a0ae0702b0a08e0702a8a06e0702a0a04e07029ca00e0702989fee0702909fae07028c9f6e0702889f4e0702849f0e0702809ece07027c9e8e0702789e2e0702749dee0702749d8e0702709d4e0702709cce0702709c6e0702709c09c16d2705a29c163a7057e9d177b81c0dd5a280df4e070364a06e070358a14e070348a20e07033ca2ce07032ca36e070320a40e070314a48e070308a52e0702fca5ae0702f4a62e0702eca68e0702e8a6ee0702e4a76e0702e4a7ce0702e4a80e0702e4a86e0702e4a8ae0702e8a90e0702eca94e0702f0a98e0702f4a9ae0702fca9ee070300aa0e070308aa2e070310aa4e070318aa6e070320aa6e07032caa8e070334aa8e07033caa8e070348aa8e070350aa6e07035caa6e070368aa4e070370aa0e01a7b8c69ae81a5bb4690f31a2be46850019ec2066d12100000074b81c0d5278381c0ce27ab81c0c927cb81c0c627e381c0c3280381c0c1281b81c0c0283381c0bf284b81c0be286b81c0bd288381c0bd289b81c0bd28b381c0bd28d381c0be28f381c0be291b81c0be294381c0be297381c0be29a381c0be29db81c0bd2a0b81c0bd2a3b81c0bd2a6b81c0bc2a9381c0bb2abb81c0ba2adb81c0ba2afb81c0b92b1b81c0b82b3381c0b82b4b81c0b72b6381c0b62b7b81c0b52b9381c0b52ba381c0b42bbb81c0b42bcb81c0b32be381c0b32bf381c0b32c0381c0b42c1381c0b52c2381c0b62c2b81c0b72c3b81c0b92c4381c0bb2c5381c0be2c5b81c0c12c6381c0c42c6b81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13234 :=
  Segment.checked (readColumns 128 0x1e4e0700c89d6e0702d56a89448c51b431171381c030275b81c030278b81c03027b381c03027db81c03027fb81c031281b81c031283b81c032285b81c033287381c033288b81c03428a381c03628bb81c03728d381c03828eb81c03a28fb81c03b290b81c03d292381c03f292b81c041293381c043294381c046294381c048294b81c04b294b81c04d294b81c050294b81c053294381c056293381c05a292381c05d291381c06128fb81c06528e381c06928cb81c06d28b381c071289b81c075288381c07a286b81c07e285381c083283b81c088282381c08d280b81c09227fb81c09727e381c09d27d381c0a227bb81c0a827ab81c0ae279381c0b42a24c1dee0702ece8f2876381c0c33a4c81d2e070330e971771381c0db3a5c406970c1a541c695021a4bf8692fb1a43e068ef51a33cc68af11a23c0686ef1a0bb4680ec19f3b067aeb19dbac672ea19c3a866cea19a3a8664ea1983ac65ceb1963ac652ec193bb4648ee190bbc63af218c3dd7eaf2893f996a826a2945b6a416fa8c5c0a31702905c0a5171381c0a6271381c0a8271b81c0aa272381c0ad272381c0af272b81c0b2272b81c0b6272b81c0b9272b81c0be272b81c0c2272b81c0c8272381c0cf27036440000000001eee217d381c0de27eb81c0da27fb81c0d7280b81c0d3281b81c0d0282381c0cd282b81c0ca283381c0c7283b81c0c4284381c0c1284381c0be284381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨24,32,288,304,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13495 :=
  Segment.checked (readColumns 128 0x208e0702f0a08e0702e8a08e0702dca06e0702d4a04e0702d0a02e0702c8a00e0702c09fee0702bc9fce0702b89f8e0702b09f6e0702ac9f4e0702a89f0e0702a49ece0702a09e8e07029c9e6e0702989e2e0702949dce0702949d8e0702949d2e0702949cee0702949c8e0702949c0a516ea985b0a6168a9c58ea815eaa841e0e0703749f6e070364a06e070358a16e07034ca22e070344a2ee070338a38e070330a42e070324a4ae07031ca54e070318a5ce070310a62e07030ca6ae070308a70e070304a76e070304a7ce070304a82e070304a88e070304a8ce070308a90e07030ca94e07030ca98e070314a9ce070318a9ee07031caa0e070324aa2e07032caa4e070334aa6e07033caa6e070344aa6e07034caa6e070358aa4e070360aa4e07036caa2e070378aa0e01a7b9469aea1a5bbc690f51a2bec6830219e4286691510000000075b81c0d5279b81c0ce27c381c0c927eb81c0c6280b81c0c3282b81c0c1284b81c0c0286381c0bf288381c0be28a381c0bd28c381c0bd28db81c0bc28fb81c0bc292381c0bc294381c0bb296b81c0bb299b81c0bb29cb81c0bb29fb81c0ba2a2b81c0ba2a5b81c0b92a8381c0b82aab81c0b82ad381c0b72af381c0b62b1b81c0b52b3381c0b52b5381c0b42b6b81c0b32b8381c0b32b9b81c0b22bb381c0b22bcb81c0b12be381c0b12bf381c0b12c0381c0b12c1b81c0b12c2b81c0b12c3b81c0b22c4b81c0b32c5b81c0b42c6381c0b62c7381c0b82c7b81c0ba2c8381c0bd2c9381c0c02c9b81c0c42c9b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 12557 :=
  Segment.checked (readColumns 128 0x1e6e0700b09d8e0702cd6686430ad1b42b171381c02a275b81c02a278b81c02a27bb81c02a27db81c02b280381c02b282381c02c283b81c02c285b81c02d287381c02e288b81c02f28a381c03028bb81c03228d381c03328e381c03528eb81c03728fb81c039290381c03b290b81c03d290b81c03f291381c042291381c044291381c047291381c04a291381c04d290b81c05028fb81c05328f381c05728e381c05b28d381c05e28bb81c06228ab81c066289b81c06b288381c06f287381c074286381c078285381c07d283b81c082282b81c087281b81c08c280b81c09127fb81c09727eb81c09c27db81c0a127cb81c0a727b381c0ad27a381c0b4278b81c0ba277381c0c2275381c0cb29eca1c4e070368e811f1a04686811619fc4867f0e19f42c67d0819ec186790419e4086750019cbfc670fe19bbf466afc19a3f0664fb198bec65efb196bec656fb194bec64efc192bf0646fd1903fc63702189c2984a326627c5a69c16ca685ba9a1702645c09a171381c09a271b81c09b271b81c09c272381c09e272b81c0a0272b81c0a2273381c0a5273381c0a7273b81c0aa273b81c0ae273b81c0b2273b81c0b6273b81c0ba273381c0c0272b81c0c6272381c0cd271381c0d8200000000007a3985f0e017db81c0dd27eb81c0d927f381c0d6280381c0d3280b81c0d0281381c0cd281381c0ca281b81c0c7282381c0c4282381c0c1282381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨24,32,304,320,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13653 :=
  Segment.checked (readColumns 128 0x7fb81c0c127fb81c0be27fb81c0bc27fb81c0ba27fb81c0b727f381c0b627eb81c0b427e381c0b227db81c0b027d381c0af27cb81c0ad27c381c0ac27b381c0ab27ab81c0aa279b81c0a8278b81c0a7278381c0a6277381c0a6276381c0a5274b81c0a4273b81c0a4272b81c0a4271381c0a426f2905b4a4169a90592a516029856ca9178381c0dd27db81c0d9282381c0d6285b81c0d3288b81c0d028bb81c0cd28eb81c0ca291381c0c7293381c0c5295b81c0c3297b81c0c1299b81c0bf29b381c0be29d381c0bd29eb81c0bd2a0381c0bc2a1b81c0bc2a2b81c0bd2a4381c0bd2a5381c0be2a6381c0bf2a7381c0c02a8381c0c12a8b81c0c32a9b81c0c42aa381c0c62aab81c0c82ab381c0cb2ab381c0cd2ab381c0cf2ab381c0d22ab381c0d42ab381c0d72ab381c0d92aab81c0dc2aa3806a6e31a8b9c69eec1a6bc8694f71a3bf86870519f43866d19100000075381c0d4278b81c0cc27bb81c0c727db81c0c327fb81c0c1281381c0be283381c0bd284b81c0bb286b81c0ba288381c0ba289b81c0b928b381c0b928d381c0b928eb81c0ba290b81c0ba293381c0ba295b81c0ba298b81c0ba29c381c0ba29fb81c0ba2a2b81c0ba2a5b81c0ba2a8b81c0ba2ab381c0b92adb81c0b92b0381c0b92b1b81c0b82b3b81c0b82b5381c0b72b7381c0b72b8b81c0b72ba381c0b62bbb81c0b62bcb81c0b52be381c0b52bf381c0b52c0b81c0b52c1b81c0b52c2b81c0b52c3b81c0b62c4b81c0b72c5381c0b82c6381c0ba2c6b81c0bc2c7b81c0be2c8381c0c12c8b81c0c52c9381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 12952 :=
  Segment.checked (readColumns 128 0x1e4e07021d0e2d375b81c0b359a190c2c46d0b05c4e0700b09d4e0700ac9e2e0700ac9ece0700ac9f4e0700b09fee0700b0a06e0700b0a0ce0700b4a14e0700b8a1ae0700bca20e0700c0a26e0700c4a2ce0700c8a30e0700d0a36e0700d4a3ae0700dca3ee0700e4a42e0700eca44e0700f4a46e0700fca48e070104a4ae070110a4ae07011ca4ae070124a4ae070130a48e07013ca46e07014ca42e070158a3ee070168a3ae070174a36e070184a30e070194a2ce0701a8a26e0701b8a22e0701c8a1ce0701dca18e0701f0a12e070204a0ee070214a08e07022ca04e070240a00e0702549fae0702689f6e0702809f2e0702989ece0702b09e8e0702c89e2e0702e4a813377381c0c13a2ca1d4e07032ce911e71381c0da3a4c5c693121a4c38693091a4414691021a3bf868efc1a33e468af71a23d8686f41a13cc682f219fbc467cf019e3bc676ee19cbb8670ee19b3b4668ed199bb4662ed197bb465aee1953b864eef192bbc642f218f3d588a728cbe99aa3289c05aaa126da805be9f1702805c0a11702885c4e07028c9c4e0702949c6e0702a09c8e0702a89c8e0702b49cae0702c09cae0702d09cae0702e09cce0702f09cce0703049cae07031c9c8e0703389c4e070360800000000000001d8e5179381c0de27b381c0d927c381c0d527d381c0d127db81c0ce27e381c0cb27eb81c0c727f381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨24,32,256,320,81920,98304⟩ := (cutB 288 (cutF 90112 (cutB 272 (cutA 28 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutB 272 (cutA 28 b4_ok b5_ok) (cutF 94208 b6_ok b7_ok))) (cutF 90112 (cutB 304 b8_ok b9_ok) (cutB 304 b10_ok b11_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
