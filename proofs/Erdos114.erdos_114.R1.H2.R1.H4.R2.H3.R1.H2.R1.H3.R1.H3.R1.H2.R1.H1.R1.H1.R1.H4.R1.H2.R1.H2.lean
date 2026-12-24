import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
def b0 : Box := ⟨48,56,192,208,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13286 :=
  Segment.checked (readColumns 128 0x8b381c0ae28ab81c0ad289b81c0ab289381c0aa288381c0a9287381c0a8286381c0a7285381c0a7283b81c0a6282b81c0a6281381c0a6280381c0a627eb81c0a627d381c0a627bb81c0a627ab81c0a7279381c0a8277b81c0a8276381c0a9274b81c0aa273381c0ac271b81c0ad2702bc5b8b116bad45a0ba10000074b81c0de27a381c0db27eb81c0d9282381c0d7284b81c0d6287b81c0d528a381c0d528c381c0d428e381c0d4290381c0d4291b81c0d4293b81c0d4295381c0d4296b81c0d5297b81c0d5299381c0d629a381c0d729b381c0d729c381c0d829cb81c0d929d381c0da29e381c0db29e381c0dc29eb81c0dd29eb81c0de29eb8067ae219e39c674eb19c3c552a229abe16699298c057094295435769025f2345808b16022458287160a1458284160a085808115f9fc57c7e15e9f45787c15d1ec56e7a15a1e4562781571e055477172b81c0de521e0de4e07035d367937d381c0d3499f0e00e0703450e84383381c0ce285b81c0cc288b81c0ca28b381c0c828db81c0c528fb81c0c3292381c0c1294b81c0be297381c0bb299b81c0b929c381c0b629e381c0b42a0b81c0b12a3381c0ae2a5381c0ab2a7b81c0a82a9b81c0a52abb81c0a22adb81c09f2afb81c09c2b1b81c09a2b3381c0982b5381c0972b6b81c0972b8381c0972b9b81c0972bab81c0972bc381c0982bdb81c0992beb81c09a2bfb81c09b2c0b81c09c2c1b81c09e2c2b81c0a02c3b81c0a22c4b81c0a52c5381c0a72c6381c0aa2c6b81c0ad2c7381c0b12c7b81c0b42c8381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13472 :=
  Segment.checked (readColumns 128 0x81b81c02f27eb81c02f27bb81c087438b8de0e0702d16887438b91cce070379ae2e36e0b85cce0700b89dce0700bc9e6e0700bc9f0e0700c09f8e0700c0a00e0700c4a06e0700c8a0ce0700cca10e0700d4a16e0700d8a18e0700e0a1ce0700e4a1ee0700eca20e0700f4a22e0700fca22e070104a24e07010ca24e070114a22e070120a22e070128a20e070134a1ee070140a1ce07014ca1ae070158a18e070164a16e070174a12e070180a10e070190a0ce0701a0a0ae0701b4a06e0701c4a04e0701d8a02e0701eca00e0702009fee0702149fce0702289fae07023c9fae0702509f8e0702649f6e0702789f6e07028c9f4e0702a09f4e0702b09f2e0702c49f0e0702d89eee0702e89eae0703009e6e0703149dee07032c9d2e070350800000000000000016ea216226059893169a3c5b28c16f2285c4e0702249cae07021c9d0e0702189d4e0702189dae0702189dee0702189e2e0702189e6e07021c9eae0702209ece0702249f0e0702289f2e0702309f6e0702389f8e0702409f8e0702489fae0702509fae07025c9fae0702649fae0702749f8e0702809f6e07028c9f2e07029c9eee0702ac9e8e0702c09e2e0702d49dae0702ec9d4e0703049cce070320a2f0471381c0d238dbe463af118eb9863ae018eb81c0db28f381c0d728f381c0d428f381c0d028f381c0cd28f381c0ca28f381c0c728f381c0c428eb81c0c228eb81c0bf28eb81c0bc28e381c0ba28db81c0b828db81c0b628d381c0b328cb81c0b128c381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨48,56,208,224,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13922 :=
  Segment.checked (readColumns 128 0x8cb81c0ac28c381c0aa28bb81c0a828b381c0a628a381c0a5289b81c0a4288b81c0a3287b81c0a2286381c0a1285381c0a0284381c0a0282b81c09f281b81c09f280381c09f27f381c09f27db81c09f27c381c09f27ab81c09f279381c09f278381c0a0276b81c0a0275381c0a1273b81c0a2272381c0a32702905baa516c29c5a4a9164aac57eae1075381c0de27b381c0da27fb81c0d8283381c0d6286381c0d4288b81c0d328b381c0d228db81c0d128fb81c0d0291b81c0d0293381c0d0295381c0cf296b81c0d0298381c0d0299381c0d029ab81c0d129bb81c0d129cb81c0d229db81c0d329eb81c0d429fb81c0d52a0381c0d62a0b81c0d72a1381c0d92a1b81c0da2a1b81c0db2a1b81c0dd2a1b81c0de2a1380682e419fba467cee19dbd0670fa19a40865b0c5427895c97158a4c5688f15aa3456c8a15b22056c8615b21456c8315aa04568801599fc5627d1579f055a7b172b81c0de539ecde6e070355407c37db81c0d14c9f4e04e0703392480383b81c0cc286b81c0ca289381c0c828bb81c0c628e381c0c4290b81c0c1293381c0bf295b81c0bd298381c0ba29a381c0b829cb81c0b529f381c0b22a1381c0b02a3b81c0ad2a5b81c0a92a8381c0a62aa381c0a32ac381c09f2ae381c09c2b0381c0992b1b81c0962b3b81c0942b5381c0942b6b81c0942b8381c0942b9b81c0942bab81c0952bc381c0962bd381c0972beb81c0982bfb81c09a2c0b81c09b2c1b81c09d2c2b81c09f2c3b81c0a22c4381c0a42c5381c0a72c5b81c0aa2c6b81c0ad2c7381c0b02c7b81c0b42c8381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13632 :=
  Segment.checked (readColumns 128 0x81b81c02f27f381c02f27c381c087438b8de0e0702d16887438b91cce070379b02e36e0b85cee0700b89dce0700b89e8e0700b89f2e0700bc9fae0700c0a02e0700c0a0ae0700c4a10e0700c8a16e0700d0a1ce0700d4a20e0700d8a24e0700e0a28e0700e4a2ce0700eca2ee0700f4a30e0700fca32e070104a32e07010ca32e070118a32e070120a32e07012ca30e070134a30e070140a2ee07014ca2ce070158a28e070164a24e070174a20e070184a1ce070190a18e0701a0a14e0701b0a10e0701c4a0ee0701d4a0ae0701e8a08e0701f8a04e07020ca02e070220a00e0702349fee0702449fce0702589fae07026c9f8e0702809f6e0702949f4e0702a89f2e0702c09eee0702d49ece0702ec9e6e0703049dee0703209d2e07034c80000000000000000017c9e16426059e9316aa405b68e1702305c6e07022c9cce0702289d0e0702249d4e0702249d8e0702289dee0702289e0e07022c9e4e0702309e8e0702349eae0702389eee0702409f0e0702489f2e07024c9f4e0702589f4e0702609f4e07026c9f4e0702789f4e0702849f2e0702909eee0702a09eae0702b09e6e0702c49e0e0702d49dae0702ec9d2e0703049cce070320a310171381c0d238e3dc63aef18eb9463ce018f381c0db28fb81c0d728fb81c0d328fb81c0d028fb81c0cd28fb81c0ca28fb81c0c728fb81c0c428fb81c0c128fb81c0be28f381c0bb28f381c0b928eb81c0b628eb81c0b428e381c0b228db81c0b028d381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨48,56,208,224,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13763 :=
  Segment.checked (readColumns 128 0x22ce0702b8a2ae0702b0a28e0702aca24e0702a4a22e0702a0a1ee07029ca1ae070298a16e070294a12e070290a0ee070290a08e07028ca04e07028c9fee07028c9fae0702889f4e0702889f0e0702889eae07028c9e4e07028c9dee07028c9d8e0702909d2e0702909cee0702949c8e0702989c0a716eaa45b2aa169ab0596af1602d4401d4e0703789eee0703689fee070360a0ce070358a18e070350a24e07034ca2ee070348a38e070344a40e070344a48e070340a4ee070340a56e070340a5ce070340a62e070340a68e070344a6ce070344a72e070348a76e07034ca7ae070350a7ee070354a80e070358a84e07035ca86e070360a88e070364a88e070368a8ae070370a8ae070374a88e01a2384686e51a13a8680ef19f3d0676fa19b4086610c55a5c95e931592405668d15a22856a8815aa1c56a8515a20c56882159a005647f1581f855c7d1561f05547b173381c0de521ecde8e0703513a7c37e381c0d04a9f8e04e0703351a82384381c0cb287381c0c9289b81c0c728c381c0c528eb81c0c2291381c0c0293b81c0be296381c0bc298b81c0b929b381c0b729d381c0b529fb81c0b22a2381c0b02a4381c0ad2a6b81c0aa2a8b81c0a72ab381c0a52ad381c0a22af381c09f2b1381c09c2b2b81c0992b4b81c0972b6381c0972b7b81c0962b9381c0962bab81c0962bbb81c0972bd381c0972be381c0982bfb81c0992c0b81c09b2c1b81c09c2c2b81c09e2c3b81c0a02c4b81c0a22c5b81c0a42c6381c0a72c7381c0aa2c7b81c0ad2c8381c0b12c8b81c0b42c9381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13604 :=
  Segment.checked (readColumns 128 0x81b81c02d27f381c02c27c381c086430b0de0e0702cd6686430ad1cce070379ae2b36e0ac5cee0700ac9dce0700b09e8e0700b09f2e0700b09fae0700b4a02e0700b8a0ae0700bca10e0700c0a16e0700c4a1ae0700c8a1ee0700d0a22e0700d4a26e0700dca28e0700e4a2ce0700eca2ee0700f4a2ee0700fca30e070104a30e07010ca30e070118a2ee070120a2ee07012ca2ce070138a2ae070144a28e070150a26e07015ca22e07016ca1ee07017ca1ae070188a18e070198a14e0701aca10e0701bca0ee0701cca0ce0701e0a08e0701f0a06e070204a04e070218a02e07022ca00e0702409fee0702549fce0702689fae07027c9f8e0702909f6e0702a49f4e0702b89f2e0702d09eee0702e89e8e0703009e0e0703209d2e0703488000000000000000001769e16325c59a9316a2405b28d16fa2c5c4e0702289cae0702249cee0702209d2e0702209d8e0702249dce0702249e0e0702289e2e07022c9e6e0702309e8e0702349ece07023c9eee0702449f0e07024c9f0e0702549f2e07025c9f2e0702689f2e0702749f0e0702809eee0702909ece07029c9e8e0702ac9e4e0702c09dee0702d49d8e0702e89d2e0703009cce070320a270571381c0d238c3e4634f118d39c636e018db81c0dc28db81c0d928e381c0d528e381c0d228e381c0cf28e381c0cb28e381c0c928e381c0c628e381c0c328db81c0c028db81c0be28db81c0bb28d381c0b928cb81c0b728cb81c0b428c381c0b228bb81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨48,56,192,208,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13026 :=
  Segment.checked (readColumns 128 0x21ee0702d0a1ce0702cca18e0702c8a14e0702c0a10e0702bca0ee0702bca08e0702b8a04e0702b8a00e0702b49fae0702b49f4e0702b49f0e0702b89eae0702b89e4e0702bc9dee0702bc9d8e0702c09d2e0702c49cce0702c89c6e0702d09c0b616e2e05b0bb168b00400000001d2e0703789eae0703689fce070360a0ae07035ca16e070358a20e070354a2ae070354a34e070350a3ce070350a44e070350a4ce070350a52e070354a58e070354a5ee070358a64e070358a6ae07035ca6ee07035ca72e070360a76e070364a7ae070368a7ce07036ca7ee070370a80e070370a82e070374a82e070378a82e01a0b8c680e719fbb15a9a29ebc5669429d3e16e9029bc01748d298c257a8a292c697c8825fa1857e8415fa0c57e8115f20057c7f15e9f85787d15d1f05727b15b9e856a791591e055e781561dc550771529dc5cae0703793c78379b81c0d54a9ecdf6e0703491082381381c0cf283b81c0cc286b81c0ca289381c0c828bb81c0c628e381c0c3290b81c0c1293381c0bf295b81c0bd298381c0ba29ab81c0b829d381c0b629fb81c0b32a2381c0b12a4381c0af2a6b81c0ac2a9381c0aa2ab381c0a72ad381c0a52afb81c0a22b1b81c0a02b3381c09e2b5381c09c2b6b81c09b2b8b81c09b2ba381c09a2bbb81c09a2bcb81c09a2be381c09b2bfb81c09b2c0b81c09c2c1b81c09d2c3381c09e2c4381c0a02c5381c0a12c5b81c0a32c6b81c0a62c7b81c0a82c8381c0ab2c8b81c0ae2c9b81c0b12ca381c0b52cab81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13380 :=
  Segment.checked (readColumns 128 0x206e0700ac9fae0700a89eee0702150a2a378381c0b359a150a29473381c0de6b8a4db629173381c029276b81c02a279b81c02a27bb81c02b27db81c02c27fb81c02c281381c02d282b81c02f283b81c030284b81c031285b81c033286381c034286b81c036287381c038287b81c03a287b81c03c287b81c03e287b81c041287b81c043287381c046287381c049286b81c04b286381c04e285b81c051285b81c055285381c058284381c05c283b81c060283381c064282b81c069282381c06d281b81c072281381c077281381c07c280b81c081280381c086280381c08c27fb81c09127fb81c09627f381c09b27f381c0a027eb81c0a527eb81c0aa27e381c0af27db81c0b327d381c0b827c381c0bd27ab81c0c3278b81c0ca275381c0d32000000000000000005f26058e92167a385aa8b16d2245c087171b81c086273381c085274381c084275b81c084276b81c084277b81c085278b81c085279b81c08627a381c08727b381c08927bb81c08a27c381c08c27cb81c08e27d381c09027db81c09227db81c09527db81c09827d381c09b27cb81c09e27c381c0a227b381c0a627a381c0aa279381c0af277b81c0b4276381c0ba274b81c0c0273381c0c8271381c0d2289bfc62af618abac62ce218b381c0de28bb81c0da28bb81c0d728bb81c0d428bb81c0d128bb81c0ce28bb81c0cb28bb81c0c928b381c0c628b381c0c428b381c0c128ab81c0bf28a381c0bd28a381c0bb289b81c0b9289381c0b7288b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨48,56,208,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13621 :=
  Segment.checked (readColumns 128 0x226e0702c4a24e0702bca20e0702b8a1ee0702b0a1ae0702aca18e0702a8a14e0702a4a10e0702a0a0ce07029ca06e07029ca02e07029c9fce0702989f8e0702989f2e0702989eee0702989e8e0702989e2e07029c9dce07029c9d8e07029c9d2e0702a09cce0702a49c6e0702a89c0ab16e2b45b0ae169ac4598b41000075381c0de27bb81c0da280381c0d8283b81c0d6286b81c0d4289b81c0d328c381c0d228eb81c0d2290b81c0d1292b81c0d1294b81c0d1296381c0d1297b81c0d1299381c0d129ab81c0d229c381c0d229d381c0d329e381c0d329fb81c0d42a0381c0d52a1381c0d62a1b81c0d72a2381c0d82a2b81c0d92a3381c0db2a3b81c0dc2a3b81c0dd2a338068ce11a2b98688ea1a13bc680f519ebec6730254a60a670b56a4ca4f1b582409648d159a285668815a21c56685159a0c566821592045627f1579f855c7d1561f05547b1539e85cce070375427b37a381c0d44d1f0df8e07033d227f381b81c0cc284b81c0ca287b81c0c828a381c0c528cb81c0c328f381c0c1291b81c0bf294381c0bd296b81c0bb299381c0b929bb81c0b629e381c0b42a0b81c0b22a2b81c0b02a5381c0ad2a7b81c0ab2a9b81c0a82abb81c0a62adb81c0a32afb81c0a12b1b81c09e2b3b81c09c2b5b81c09a2b7381c0992b8b81c0982ba381c0982bbb81c0982bcb81c0982be381c0992bfb81c09a2c0b81c09b2c1b81c09c2c2b81c09d2c3b81c09f2c4b81c0a12c5b81c0a32c6b81c0a52c7381c0a72c8381c0aa2c8b81c0ad2c9381c0b12ca381c0b42ca381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13547 :=
  Segment.checked (readColumns 128 0x81b81c02b27f381c02a27c381c085428a4de0e0702cd6685428a51cce070379ae2936e0a45cce0700a49dce0700a49e6e0700a89f0e0700a89fae0700aca02e0700b0a08e0700b4a0ee0700b8a14e0700bca18e0700c0a1ee0700c8a22e0700cca24e0700d4a26e0700dca28e0700e0a2ae0700e8a2ce0700f4a2ce0700fca2ce070104a2ce070110a2ce070118a2ae070124a28e070130a28e07013ca26e070148a22e070154a20e070164a1ce070174a1ae070180a16e070190a14e0701a4a12e0701b4a0ee0701c4a0ce0701d8a0ae0701eca08e070200a06e070210a04e070224a02e070238a00e070250a00e0702649fee0702789fce07028c9fae0702a09f8e0702b49f4e0702cc9f0e0702e49eae0702fc9e2e07031c9d4e0703488000000000000000001729f161a5c5969216923c5b08c16ea285c089172381c088273381c087274b81c087275b81c088276b81c088277b81c089278381c08a279381c08b279b81c08c27ab81c08e27b381c09027bb81c09227bb81c09427c381c09627c381c09927bb81c09c27bb81c09f27b381c0a327ab81c0a7279b81c0ab278b81c0af277381c0b4276381c0ba274b81c0c0273381c0c8271b81c0d128a3f062cf418b3a862ee218bb81c0de28c381c0da28c381c0d728c381c0d428cb81c0d128cb81c0ce28cb81c0cb28c381c0c828c381c0c528c381c0c328c381c0c028bb81c0be28bb81c0bb28b381c0b928ab81c0b728a381c0b528a381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨48,56,208,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13492 :=
  Segment.checked (readColumns 128 0x87b81c0b4287381c0b2286b81c0b1285b81c0af285381c0ae284381c0ad283381c0ac282381c0ac281381c0ab27fb81c0ab27eb81c0aa27d381c0aa27c381c0aa27ab81c0aa279b81c0aa278381c0ab276b81c0ab275381c0ac274381c0ac272b81c0ad271381c0ae26fabc5b6b116bacc5a4b61652ec400001d4e0703789eee070368a00e07035ca10e070358a1ce070350a28e07034ca32e07034ca3ce070348a44e070348a4ce070344a54e070344a5ae070344a62e070344a68e070348a6ee070348a72e07034ca78e07034ca7ce070350a80e070354a84e070358a88e070358a8ae07035ca8ce070360a8ee070368a90e07036ca90e070370a92e070378a90e01a438868ee61a33ac688f01a13d467efb53a60a77025624ca6d0b5723ca5918582349648a1592205668615921456483158a08562811581fc55c7e1569f45567c1549f054e7b1521e85cce0703753c7b37ab81c0d34b1f4dfae0703391882382381c0cb285381c0c9287b81c0c628ab81c0c428d381c0c228fb81c0c0292381c0be294b81c0bc297381c0ba299b81c0b829c381c0b629eb81c0b42a1381c0b22a3b81c0af2a5b81c0ad2a8381c0ab2aab81c0a92acb81c0a62aeb81c0a42b0b81c0a22b2b81c0a02b4b81c09d2b6b81c09c2b8381c09b2b9b81c09a2bb381c09a2bcb81c09a2bdb81c09a2bf381c09a2c0b81c09b2c1b81c09c2c2b81c09d2c4381c09e2c5381c0a02c6381c0a12c6b81c0a32c7b81c0a52c8b81c0a82c9381c0ab2ca381c0ae2cab81c0b12cb381c0b52cbb81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13523 :=
  Segment.checked (readColumns 128 0x206e0700a09fce0700a09f0e0702110827378381c0b2592110827473381c0de6b898db826173381c027276b81c027279b81c02727c381c02827e381c028280381c029282381c02a283b81c02b284b81c02c286381c02e287381c02f288381c031288b81c032289381c034289b81c03628a381c03828a381c03a28ab81c03d28ab81c03f28ab81c04128a381c04428a381c047289b81c04a289381c04d289381c050288b81c053287b81c057287381c05b286381c05e285b81c063285381c067284b81c06b284381c070283b81c074283381c079282b81c07e282381c083281b81c088281b81c08d281381c092280b81c097280381c09c280381c0a227fb81c0a727eb81c0ac27e381c0b227d381c0b827bb81c0be279381c0c6275381c0d120000000000000000005b27c58296164a485a08e16b22c5b6891702205c6e07021c9cae07021c9d0e0702189d4e07021c9d8e07021c9dce0702209e0e0702249e2e0702289e6e07022c9e8e0702349eae07023c9ece0702449ece07024c9eee0702549eee0702609ece07026c9ece0702789eae0702889e8e0702989e4e0702a89e0e0702bc9dce0702d09d6e0702e49d2e0703009cce07031c9c6e070344a1eff1893d8624ed189b90628e018a381c0dc28a381c0d928ab81c0d628ab81c0d328ab81c0d028ab81c0cd28ab81c0ca28ab81c0c828a381c0c528a381c0c3289b81c0c0289b81c0be289381c0bc289381c0ba288b81c0b8288381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨56,64,192,208,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13288 :=
  Segment.checked (readColumns 128 0x8bb81c0ae28b381c0ad28a381c0ab289b81c0aa288b81c0a9287b81c0a8286b81c0a7285b81c0a6284b81c0a5283b81c0a5282381c0a4281381c0a427fb81c0a427eb81c0a427d381c0a427bb81c0a527a381c0a5278b81c0a6277b81c0a6276381c0a7274b81c0a8273381c0aa271b81c0ab2702b45b8af16bac85a0b710000076381c0dd27bb81c0da27fb81c0d8282b81c0d7285b81c0d6288381c0d528ab81c0d428d381c0d328f381c0d3291381c0d3292b81c0d3294381c0d3296381c0d3297381c0d4298b81c0d429a381c0d529b381c0d629c381c0d629d381c0d729db81c0d829eb81c0d929f381c0da29fb81c0db2a0381c0dc2a0381c0dd2a0381c0de2a038067ee319f3a067aed19d3cd529f29bbe96497299c0d6c92295c39748f25e23057c8a15f22057e8615fa1057c8315f20457a8015e1fc5767d15d1f05707b15a9e8566791581e4558781541e05d2e0703714279379b81c0d64c9e8df6e07034d227e380b81c0d0283381c0ce285b81c0cc288b81c0c928ab81c0c728d381c0c528fb81c0c3292381c0c0294b81c0be297381c0bb299381c0b929bb81c0b629e381c0b32a0b81c0b12a2b81c0ae2a5381c0ab2a7381c0a82a9b81c0a52abb81c0a22adb81c09f2afb81c09c2b1b81c09a2b3381c0982b5381c0972b6b81c0972b8381c0972b9381c0972bab81c0972bc381c0982bd381c0992beb81c09a2bfb81c09b2c0b81c09d2c1b81c09e2c2b81c0a02c3b81c0a22c4381c0a52c5381c0a72c5b81c0aa2c6b81c0ad2c7381c0b12c7b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13411 :=
  Segment.checked (readColumns 128 0x83b81c030281381c02f27e381c088440bcdece070221102f377b81c0ca652d16887438b95c6e06b0b89bc2e174381c02e277381c02f27a381c02f27c381c03027e381c030280381c031281b81c032283381c033284b81c035285b81c036286b81c037287381c039288381c03b288b81c03d288b81c03f289381c041289381c043289381c045289381c048288b81c04a288b81c04d288381c050287b81c053287381c056286b81c059285b81c05c285381c060284381c064283381c068282b81c06d282381c071281381c076280b81c07a280381c07f27fb81c08427f381c08927eb81c08e27e381c09327db81c09927db81c09e27d381c0a327d381c0a727cb81c0ac27c381c0b127bb81c0b627b381c0bb27a381c0c0279381c0c6277381c0cd273381c0d72000000000000000005da8858c9a1672545aa9116da385c08c171b81c08b273381c08a274b81c089275b81c089276b81c089277b81c089278b81c08a279b81c08a27ab81c08b27bb81c08d27c381c08e27cb81c09027d381c09227db81c09427e381c09627e381c09827e381c09b27e381c09e27db81c0a227d381c0a527c381c0a927b381c0ad279b81c0b2278381c0b7276381c0bc274b81c0c3272b81c0ca28bc05c4e070354e36f718e3b8638e318e381c0dd28eb81c0da28eb81c0d628eb81c0d228eb81c0cf28eb81c0cc28eb81c0c928eb81c0c628eb81c0c328eb81c0c028e381c0be28e381c0bb28db81c0b928db81c0b728d381c0b428cb81c0b228c381c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨56,64,208,224,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13924 :=
  Segment.checked (readColumns 128 0x8d381c0ad28cb81c0ab28bb81c0a928b381c0a728ab81c0a528a381c0a4289381c0a3288381c0a2287381c0a1286381c0a0285381c09f283b81c09f282b81c09e281381c09e280381c09d27eb81c09d27d381c09d27c381c09d27ab81c09e279381c09e277b81c09e276381c09f274b81c09f273381c0a0271b81c0a12702885b8a316ba945a0a71642a457cac1076b81c0dd27c381c0da280381c0d7283b81c0d5286b81c0d4289b81c0d228c381c0d128e381c0d0290381c0cf292381c0cf294381c0cf295b81c0ce297b81c0ce298b81c0cf29a381c0cf29bb81c0d029cb81c0d029db81c0d129eb81c0d229fb81c0d32a0b81c0d42a1381c0d52a1b81c0d62a2381c0d72a2b81c0d92a3381c0da2a3381c0dc2a2b81c0dd2a2b80688e11a1b98682ea19fbc067af519d3f066b041974394a9e25625855e921592385668c15a2245688715a21856884159a08564811589fc55e7e1569f45567c175381c0db521f0deae0703513a7d37e381c0d04b1fce04e0703391c82384381c0cc286b81c0c9289381c0c728bb81c0c528e381c0c3290b81c0c1292b81c0bf295381c0bc297b81c0ba29a381c0b829cb81c0b529eb81c0b22a1381c0af2a3b81c0ad2a5b81c0a92a7b81c0a62aa381c0a32ac381c09f2ae381c09c2afb81c0992b1b81c0972b3b81c0952b5381c0942b6b81c0942b8381c0942b9381c0952bab81c0952bc381c0962bd381c0972be381c0982bfb81c09a2c0b81c09c2c1b81c09d2c2b81c09f2c3b81c0a22c4381c0a42c5381c0a72c5b81c0aa2c6381c0ad2c7381c0b12c7b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13566 :=
  Segment.checked (readColumns 128 0x83b81c030281381c03027eb81c088440bcdece07021d0e2e377b81c0b45a21d0e2e471b81ae2e26f0b85d0e0700b89dee0700b89eae0700b89f2e0700bc9fce0700c0a04e0700c0a0ae0700c4a10e0700c8a16e0700d0a1ce0700d4a20e0700d8a26e0700e0a28e0700e4a2ce0700eca2ee0700f4a30e0700fca32e070104a34e07010ca34e070118a34e070120a34e07012ca32e070134a30e070140a2ee07014ca2ce070158a2ae070164a24e070174a20e070184a1ce070190a18e0701a0a14e0701b0a12e0701c4a0ee0701d4a0ae0701e4a08e0701f8a04e07020ca02e070220a00e0702309fce0702449fae0702589f8e07026c9f6e0702809f4e0702949f2e0702ac9f0e0702c09eee0702d49eae0702ec9e4e0703089dce0703289cce0703588000000000000000000180a01652645a29516ba485ba901702385c8e0702349cce0702349d2e0702309d6e0702309dae0702349dee0702349e2e0702389e4e07023c9e8e0702409eae0702489eee0702509f0e0702589f0e0702609f2e0702689f2e0702749f2e0702809f2e07028c9f0e0702989ece0702a89e8e0702b89e4e0702c89dee0702dc9d8e0702f09d2e07030ca230a72b81c0ca38c3fdc4e070354e36f518e3b4638e218eb81c0dd28eb81c0da28f381c0d628f381c0d228f381c0cf28f381c0cc28f381c0c828f381c0c528f381c0c328f381c0c028f381c0bd28eb81c0ba28eb81c0b828eb81c0b528e381c0b328db81c0b128d381c0af2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨56,64,208,224,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13777 :=
  Segment.checked (readColumns 128 0x22ce0702bca2ae0702b4a28e0702aca26e0702a8a24e0702a0a20e07029ca1ee070294a1ae070290a16e070290a10e07028ca0ce070288a08e070288a02e0702849fee0702849f8e0702849f4e0702849eee0702849e8e0702849e4e0702849dee0702889d8e0702889d2e07028c9cce07028c9c6e0702909c0a516e29c5b0a81692a8594ad15fac8401dae0703749f2e070364a02e07035ca10e070354a1ce070350a28e070348a32e070344a3ae070344a42e070340a4ae07033ca52e07033ca5ae07033ca60e07033ca66e07033ca6ce070340a70e070340a76e070344a7ae070348a7ee070348a82e07034ca86e070350a88e070354a8ae07035ca8ce070360a8ee070364a90e070368a90e070370a8ee070374a8ee01a338868ae61a23ac684f019fbd8678fc19c4106630e54a5c95a9215823c5628c15922456488159218564841592085628115820055c7e1569f45567c1541ec5d4e070369427c37ab81c0d34d1f4dfae0703412680381b81c0cd284381c0ca287381c0c8289b81c0c628c381c0c428eb81c0c2291381c0c0293b81c0be296381c0bc298b81c0b929ab81c0b729d381c0b529fb81c0b22a1b81c0b02a4381c0ad2a6b81c0aa2a8b81c0a72aab81c0a42acb81c0a22aeb81c09f2b0b81c09c2b2b81c0992b4b81c0972b6381c0972b7b81c0962b9381c0962ba381c0972bbb81c0972bd381c0982be381c0982bfb81c09a2c0b81c09b2c1b81c09c2c2b81c09e2c3b81c0a02c4b81c0a22c5381c0a52c6381c0a72c6b81c0aa2c7b81c0ad2c8381c0b12c8b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13534 :=
  Segment.checked (readColumns 128 0x20ee0700b8a04e0700b49fae07021d0e2d37b381c086430b0ddee07032994b359a190c2c571b81ac2b26f0ac5d0e0700ac9dee0700b09e8e0700b09f2e0700b49fae0700b4a02e0700b8a0ae0700bca10e0700c0a16e0700c4a1ae0700c8a20e0700d0a24e0700d4a26e0700dca2ae0700e4a2ce0700eca2ee0700f4a30e0700fca30e070104a30e07010ca30e070118a30e070120a2ee07012ca2ee070138a2ce070144a2ae070150a26e07015ca22e07016ca1ee07017ca1ae070188a18e070198a14e0701a8a10e0701bca0ee0701cca0ce0701e0a08e0701f0a06e070204a04e070218a02e07022ca00e0702409fee0702549fce0702689fae07027c9f8e0702909f6e0702a49f4e0702bc9f0e0702d09ece0702e89e6e0703049dee0703249cee070354800000000000000000017ca016426459e9516aa485b68f1702345c6e0702309cae0702309d0e07022c9d4e0702309d8e0702309dce0702309e0e0702349e2e0702389e6e0702409e8e0702449eae07024c9ece0702549eee07025c9f0e0702649f0e0702709f0e07027c9eee0702889ece0702949eae0702a49e6e0702b49e2e0702c89dce0702d89d6e0702f09d0e0703089cae070328a270271381c0d438bbdc630ef18cb94632e018d381c0db28d381c0d728db81c0d428db81c0d128db81c0cd28db81c0ca28db81c0c728db81c0c528db81c0c228db81c0bf28d381c0bd28d381c0ba28cb81c0b828cb81c0b528c381c0b328bb81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨56,64,192,208,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13018 :=
  Segment.checked (readColumns 128 0x88381c0b4287b81c0b2286b81c0b1285b81c0b0285381c0af284381c0ae283381c0ad282381c0ad281381c0ac27fb81c0ac27eb81c0ac27d381c0ac27bb81c0ac27ab81c0ac279381c0ad277b81c0ad276381c0ae274b81c0af273381c0b0271b81c0b22702cc5b8b516c2e05a4bd10000000076381c0dd27bb81c0da280381c0d8283b81c0d6286b81c0d5289381c0d528bb81c0d428e381c0d4290381c0d3292381c0d3294381c0d4295b81c0d4297381c0d4298b81c0d529a381c0d529bb81c0d629cb81c0d629db81c0d729eb81c0d829fb81c0d92a0381c0da2a1381c0db2a1b81c0dc2a1b81c0dd2a2381c0de2a2380688e01a1b90684e91a0bb55a9729fbcd649229e3e96c8e29c409728b299c2d7689292c75788725ea1457a8315ea0857a8015e1fc5767e15d1f45727c15b9ec56a7a1599e4562791571e0554781539dc54677174b81c0db4d9e4de8e070351247c37e381c0d1281381c0ce284381c0cc286b81c0c9289381c0c728bb81c0c528e381c0c3290b81c0c1293381c0bf295b81c0bc298381c0ba29ab81c0b829d381c0b629f381c0b32a1b81c0b12a4381c0ae2a6b81c0ac2a8b81c0a92ab381c0a72ad381c0a52af381c0a22b1381c0a02b3381c09e2b5381c09c2b6b81c09b2b8381c09b2b9b81c09a2bb381c09a2bcb81c09a2be381c09b2bf381c09b2c0b81c09c2c1b81c09d2c2b81c09e2c3b81c0a02c4b81c0a12c5b81c0a32c6b81c0a62c7b81c0a82c8381c0ab2c8b81c0ae2c9381c0b12ca381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13342 :=
  Segment.checked (readColumns 128 0x20ee0700b0a04e0700ac9f8e0702150a2a37b381c085428a8ddee07032994b359a150a29571b81ac2926f0a45cee0700a49dce0700a89e6e0700a89f0e0700ac9f8e0700b09fee0700b0a04e0700b4a0ae0700bca0ee0700c0a12e0700c4a16e0700cca1ae0700d0a1ce0700d8a1ee0700e0a1ee0700e8a1ee0700f0a20e0700f8a1ee070104a1ee07010ca1ee070118a1ce070120a1ae07012ca1ae070138a18e070144a16e070154a14e070160a12e070170a0ee070180a0ce070190a0ae0701a4a08e0701b4a06e0701c8a04e0701dca02e0701f0a02e070204a00e0702189fee07022c9fee0702409fce0702589fce07026c9fae0702809fae0702949f8e0702a89f6e0702bc9f4e0702cc9f2e0702e09eee0702f89e8e0703109e0e07032c9cee07035880000000000000000162a6160a6859494168a405ae8d16e22c5c089172381c088273b81c087274b81c087275b81c087277381c087278381c088278b81c089279b81c08a27ab81c08b27b381c08c27bb81c08e27c381c09027cb81c09227d381c09427d381c09727d381c09a27cb81c09d27cb81c0a027bb81c0a427b381c0a827a381c0ac278b81c0b0277381c0b6275b81c0bb274381c0c2272b81c0ca271381c0d5289bec628f318aba062ae018b381c0dd28b381c0d928b381c0d628b381c0d328bb81c0d028b381c0cd28b381c0ca28b381c0c728b381c0c528ab81c0c228ab81c0c028a381c0be28a381c0bc289b81c0ba289381c0b8288b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨56,64,208,224,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13627 :=
  Segment.checked (readColumns 128 0x89b81c0b2289381c0b0288b81c0ae287b81c0ad287381c0ab286b81c0a9285b81c0a8284b81c0a7283b81c0a7282b81c0a6281b81c0a5280381c0a527f381c0a527db81c0a527cb81c0a427b381c0a5279b81c0a5278b81c0a5277381c0a5275b81c0a6274381c0a6272b81c0a7271b81c0a82702a45b8ab16c2b05a4af165ac840001dce0703749f2e070364a04e07035ca12e070354a1ee070350a28e07034ca34e070348a3ce070344a46e070340a4ee070340a54e070340a5ce070340a62e070340a68e070340a6ee070340a74e070344a78e070348a7ee070348a82e07034ca84e070350a88e070354a8ce070358a8ee07035ca90e070360a92e070364a92e07036ca92e070370a92e070378a92e01a438c68ee71a33b0688f11a13d867cfc19d4114e9729a4355692293c795c8f25823056289158a1c56286158a105608315820455e801571fc5587e1551f45507c1529ec5d4e0703693e7c37b381c0d34b9f8dfae07033d1c82382381c0cc284b81c0c9287b81c0c728a381c0c528cb81c0c328f381c0c1291b81c0bf294381c0bd296b81c0bb299381c0b829bb81c0b629db81c0b42a0381c0b22a2b81c0af2a5381c0ad2a7381c0ab2a9b81c0a82abb81c0a62adb81c0a32afb81c0a02b1b81c09e2b3b81c09c2b5381c09a2b7381c0992b8b81c0982ba381c0982bb381c0982bcb81c0992be381c0992bf381c09a2c0b81c09b2c1b81c09c2c2b81c09d2c3b81c09f2c4b81c0a12c5b81c0a32c6b81c0a52c7381c0a82c8381c0aa2c8b81c0ae2c9381c0b12c9b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13494 :=
  Segment.checked (readColumns 128 0x83b81c02c281381c02b27eb81c085428a8deee0702150a2a377b81c0ca652cd6685428a55c6e06b0a49bc29174381c029277381c02927a381c02a27cb81c02a27eb81c02b280b81c02c282381c02d283b81c02e285381c02f286b81c030287b81c032288b81c033289381c03528a381c03728ab81c03828b381c03a28b381c03d28bb81c03f28bb81c04128b381c04428b381c04628b381c04928ab81c04c28a381c04f289b81c052289381c055288381c059287381c05d286b81c060285b81c064285381c069284b81c06d283b81c071283381c076282b81c07b282381c07f281b81c084281381c089280b81c08e280381c09327fb81c09927f381c09e27eb81c0a327e381c0a827db81c0ae27d381c0b327bb81c0b927a381c0c0278381c0c8273b81c0d5200000000000000000005da8058c99166a505a89116ca385be8d171381c08b272b81c08b273b81c08b274b81c08b275b81c08b276b81c08b277b81c08c278b81c08d279381c08f279b81c09027a381c09227ab81c09427b381c09627bb81c09827bb81c09b27bb81c09e27b381c0a127ab81c0a527a381c0a8279381c0ac278381c0b1277381c0b6275b81c0bb274381c0c2272b81c0ca271381c0d428a3e462af118ab9c62ce018b381c0dd28bb81c0d928bb81c0d628bb81c0d228c381c0cf28c381c0cc28c381c0ca28c381c0c728bb81c0c428bb81c0c228bb81c0bf28b381c0bd28b381c0ba28ab81c0b828a381c0b628a381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨56,64,208,224,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13501 :=
  Segment.checked (readColumns 128 0x87b81c0b5287381c0b3286b81c0b1286381c0b0285b81c0ae284b81c0ad283b81c0ac282b81c0ab281b81c0aa280b81c0a927fb81c0a927e381c0a927d381c0a927bb81c0a827ab81c0a8279381c0a9277b81c0a9276b81c0a9275381c0aa273b81c0aa272381c0ab271381c0ac26f2b45b6af16b2c45a2b41652e0400001dce0703709f4e070364a04e07035ca12e070354a20e070350a2ae07034ca34e070348a3ee070344a48e070344a50e070340a58e070340a5ee070340a64e070340a6ce070344a72e070344a76e070348a7ce070348a80e07034ca84e070350a88e070350a8ce070354a8ee070358a92e07035ca94e070364a94e070368a96e07036ca96e070370a96e070378a96e01a538c692e81a43b068cf11a23dc682fd52a58a7b0455244a6f0d56238a5b1a5722c95e8915821c5608515821056082157a0455c801569fc5567e1551f45507c1529ec5447b175381c0da4e1f0dece070349267e37f381c0ce282381c0cb285381c0c8288381c0c628ab81c0c428d381c0c228fb81c0c0292381c0be294b81c0bb297381c0b9299b81c0b729c381c0b529eb81c0b32a1381c0b12a3381c0af2a5b81c0ad2a8381c0ab2aa381c0a82acb81c0a62aeb81c0a42b0b81c0a22b2b81c09f2b4b81c09d2b6381c09c2b8381c09b2b9b81c09a2bb381c09a2bc381c09a2bdb81c09a2bf381c09a2c0381c09b2c1b81c09c2c2b81c09d2c3b81c09e2c4b81c0a02c5b81c0a12c6b81c0a32c7b81c0a62c8b81c0a82c9381c0ab2c9b81c0ae2cab81c0b12cb381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13475 :=
  Segment.checked (readColumns 128 0x20ee0700a4a04e0700a49fae070211082837bb81c0844209cddee07032592b2592110827571b81ac2726f09c5cee07009c9dce07009c9e8e07009c9f2e0700a09fae0700a0a02e0700a4a08e0700a8a0ee0700aca14e0700b0a18e0700b8a1ce0700bca20e0700c4a22e0700c8a26e0700d0a28e0700d8a28e0700e0a2ae0700e8a2ae0700f4a2ae0700fca2ae070104a2ae070110a28e07011ca28e070128a26e070134a24e070140a22e07014ca1ee07015ca1ce07016ca1ae070178a16e07018ca14e07019ca12e0701aca10e0701c0a0ee0701d0a0ce0701e4a0ae0701f8a08e07020ca06e070220a04e070234a02e070248a02e07025ca00e0702709fee0702889fce07029c9fae0702b09f6e0702c89f2e0702e09ece0702fc9e2e0703209d0e0703548000000000000000000170a0161a60596931692405b08e16ea305c08a172381c08a273381c08a274381c08a275b81c08a276381c08a277381c08b278381c08c278b81c08e279b81c08f27a381c09127a381c09327ab81c09527b381c09727b381c09a27ab81c09d27ab81c0a027a381c0a4279b81c0a8278b81c0ac277b81c0b0276b81c0b5275b81c0bb274381c0c1272b81c0c9271381c0d4287bf0622f4188ba8624e2189b81c0de289b81c0db28a381c0d828a381c0d428a381c0d128a381c0cf28a381c0cc28a381c0c928a381c0c7289b81c0c4289b81c0c2289b81c0bf289381c0bd288b81c0bb288b81c0b9288381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,64,192,224,81920,98304⟩ := (cutA 56 (cutF 90112 (cutB 208 b0_ok (cutF 86016 b1_ok b2_ok)) (cutB 208 b3_ok (cutF 94208 b4_ok b5_ok))) (cutF 90112 (cutB 208 b6_ok (cutF 86016 b7_ok b8_ok)) (cutB 208 b9_ok (cutF 94208 b10_ok b11_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
