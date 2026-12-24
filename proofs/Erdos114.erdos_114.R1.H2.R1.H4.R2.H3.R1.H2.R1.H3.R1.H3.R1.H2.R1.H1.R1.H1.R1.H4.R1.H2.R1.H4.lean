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
def b0 : Box := ⟨48,56,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13437 :=
  Segment.checked (readColumns 128 0x236e0702aca34e0702a4a32e07029ca30e070294a2ce07028ca2ae070288a28e070280a24e07027ca20e070278a1ce070274a16e070270a12e070270a0ee07026ca08e07026ca04e0702689fee0702689f8e0702689f4e0702689eee0702689e8e0702689e2e0702689dce07026c9d6e07026c9d0e0702709cae0702749c4e0702749bc9e16c27c5a2a1164288580a4174b81c0de27b381c0db27f381c0d8282b81c0d6286381c0d3288b81c0d228b381c0d028db81c0ce28fb81c0cd291b81c0cc293b81c0cb295381c0cb296b81c0cb298381c0cb299b81c0cb29b381c0cb29c381c0cc29d381c0cc29eb81c0cd29f381c0ce2a0381c0cf2a1381c0d12a1b81c0d22a2381c0d32a2b81c0d52a3381c0d62a3381c0d82a3381c0da2a2b81c0db2a2b81c0dd2a2380686e31a0ba067eed19ebc8674f919b40065f0918fc744000000000013492172b81c0de279381c0d527cb81c0d127fb81c0cf282381c0cd284b81c0cb287381c0c9289381c0c728bb81c0c628e381c0c4290b81c0c2292b81c0c0295381c0be297b81c0bc29a381c0ba29c381c0b729eb81c0b52a1381c0b22a3381c0b02a5b81c0ad2a7b81c0aa2a9b81c0a72abb81c0a42adb81c0a12afb81c09e2b1b81c09c2b3381c09a2b4b81c09a2b6381c0992b7b81c0992b8b81c0992ba381c09a2bbb81c09a2bcb81c09b2bdb81c09d2beb81c09e2c0381c0a02c0b81c0a12c1b81c0a32c2b81c0a62c3b81c0a82c4381c0ab2c4b81c0ae2c5b81c0b12c6381c0b52c6b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13217 :=
  Segment.checked (readColumns 128 0x81381c03227eb81c03227bb81c089448c4de0e0702d16888440c11cce070379b03036e0c05cee0700c09dee0700c09e8e0700c09f4e0700c49fce0700c4a04e0700c8a0ce0700cca12e0700d0a1ae0700d4a1ee0700d8a24e0700e0a28e0700e4a2ce0700eca30e0700f4a34e0700f8a36e070100a38e070108a3ae070110a3ce07011ca3ce070124a3ce070130a3ce070138a3ce070144a3ae070150a38e07015ca34e070168a30e070178a2ce070184a26e070194a22e0701a4a1ce0701b4a18e0701c4a14e0701d4a10e0701e8a0ce0701f8a08e07020ca04e070220a00e0702309fce0702449fae0702589f6e07026c9f4e0702809f0e0702949eee0702a89ece0702c09e8e0702d49e4e0702ec9e0e0703089dae0703249cee07034c80000000000000000000174a816327c59e9a16aa585b6941702485c6e0702449cae0702409cee0702409d2e0702409d6e0702409dae0702449dee0702489e0e07024c9e2e0702509e6e0702589e8e07025c9e8e0702649eae07026c9eae0702789eae0702849eae0702909eae07029c9e8e0702a89e4e0702b89e0e0702c89dce0702dc9d6e0702f09d0e0703089cae070324a270471381c0d338c3e0634f018db94636e018e381c0db28eb81c0d728eb81c0d428f381c0d028f381c0cd28f381c0ca28f381c0c728fb81c0c428fb81c0c128fb81c0be28f381c0bb28f381c0b928f381c0b628eb81c0b428eb81c0b128e381c0af28e381c0ad2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨48,56,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13290 :=
  Segment.checked (readColumns 128 0x22ee0702b8a2ce0702b0a2ae0702a8a28e0702a0a24e07029ca22e070294a20e070290a1ce07028ca18e070288a14e070284a0ee070280a0ae070280a06e07027ca00e07027c9fce07027c9f6e0702789f2e0702789ece0702789e6e0702789e0e07027c9dce07027c9d6e07027c9d0e0702809cae0702849c4e0702889bca316d2905a6a5165a9c582a915c2b85d4e0703789ece0703689fee070360a0ce070358a18e070350a24e070348a2ee070340a38e07033ca40e070338a48e070334a50e070334a58e070330a5ee070330a64e070330a6ae070330a70e070334a74e070334a78e070338a7ce070338a80e07033ca84e070340a88e070344a8ae07034ca8ce070350a8ee070354a90e07035ca90e070360a90e070368a90e070370a8ee070378a8ce01a2b90688e91a13b867ef319e3e867101199c2464f18100000000000072b81c0dd279381c0d427d381c0d0280381c0ce282b81c0cb285381c0c9287b81c0c828a381c0c628c381c0c428eb81c0c2291381c0c0293b81c0bf296381c0bd298381c0bb29ab81c0b929d381c0b729fb81c0b52a2381c0b22a4381c0b02a6b81c0ae2a8b81c0ab2ab381c0a82ad381c0a62af381c0a32b0b81c0a12b2b81c09f2b4381c09d2b6381c09c2b7b81c09c2b8b81c09c2ba381c09b2bbb81c09c2bcb81c09c2be381c09d2bf381c09e2c0381c09f2c1381c0a02c2381c0a22c3381c0a42c4381c0a62c5381c0a92c5b81c0ab2c6381c0ae2c7381c0b22c7b81c0b52c8381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13157 :=
  Segment.checked (readColumns 128 0x204e0700bc9fae0700bc9eee07021d0e2e378381c0b45a21d0e2d473381c0de6b8b4db82d173b81c02d277381c02d27a381c02d27cb81c02e27f381c02e281381c02f283381c030284b81c031286381c032287b81c033288b81c035289b81c03628ab81c03828bb81c03a28cb81c03b28d381c03d28db81c03f28db81c04228e381c04428e381c04628e381c04928e381c04c28db81c04e28d381c05128cb81c05428c381c05828b381c05b28a381c05f288b81c062287b81c066286b81c06a285b81c06f284b81c073283b81c077283381c07c282381c081281381c086280b81c08a27fb81c08f27f381c09427eb81c09927db81c09f27d381c0a427cb81c0a927bb81c0ae27b381c0b427a381c0ba279381c0c0277381c0c8274381c0d32000000000000000000005b2a45889e166a645a89516ca485be90171381c08f272381c08f273381c08f274381c08f275381c08f276381c090277381c090277b81c091278381c093279381c094279381c096279b81c09827a381c09a27a381c09d27a381c0a027a381c0a3279b81c0a6279381c0a9278b81c0ad277b81c0b2276b81c0b6275b81c0bc274381c0c2272b81c0c9271381c0d2289bec62af318b3a462ee118bb81c0dd28c381c0da28cb81c0d628cb81c0d328d381c0d028d381c0cc28d381c0c928d381c0c728d381c0c428d381c0c128d381c0be28d381c0bc28d381c0b928cb81c0b728cb81c0b528c381c0b228bb81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨48,56,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13772 :=
  Segment.checked (readColumns 128 0x232e0702b0a30e0702a8a2ee0702a0a2ce070298a2ae070290a28e07028ca26e070284a22e070280a20e070278a1ce070274a18e070270a14e07026ca10e070268a0ae070268a06e070264a00e0702649fce0702609f6e0702609f0e0702609ece0702609e6e0702609e0e0702609dae0702609d4e0702649cee0702649c6e0702649c09a16da6c5a89b1652705869d174b81c0de5c284dece07036c9fee070360a0ce070354a18e070348a24e070340a2ee070338a38e070330a40e070328a48e070324a50e070320a58e07031ca5ee070318a64e070318a6ae070318a70e070318a76e070318a7ae07031ca7ee070320a82e070324a86e070328a8ae07032ca8ce070330a8ee070338a92e07033ca92e070344a94e07034ca94e070350a94e070358a94e070360a94e070368a92e070374a90e01a3b8868ae71a1bb0682f219ebe0674fe19a418659111000000000072b81c0dd278b81c0d427c381c0d027eb81c0ce281381c0cc283b81c0ca285b81c0c8287b81c0c728a381c0c528c381c0c428eb81c0c2291381c0c1293381c0bf295b81c0be298381c0bc29ab81c0ba29cb81c0b829f381c0b62a1b81c0b42a4381c0b22a6381c0b02a8b81c0ad2aab81c0ab2acb81c0a82aeb81c0a52b0b81c0a32b2381c0a22b3b81c0a02b5381c09f2b6b81c09f2b8381c09e2b9381c09e2bab81c09f2bbb81c09f2bd381c0a02be381c0a12bf381c0a22c0381c0a42c1381c0a62c2381c0a82c2b81c0aa2c3b81c0ac2c4381c0af2c5381c0b22c5b81c0b62c6381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12856 :=
  Segment.checked (readColumns 128 0x81381c03327eb81c03227bb81c089448c8de0e0702d56a89448c51cce070379b03136e0c05cee0700c09dce0700c09e8e0700c09f4e0700c49fee0700c4a06e0700c8a0ee0700cca14e0700d0a1ce0700d4a22e0700d8a26e0700dca2ce0700e0a30e0700e8a34e0700f0a38e0700f4a3ce0700fca3ee070104a40e07010ca42e070118a44e070120a46e070128a46e070134a46e070140a44e070148a44e070154a40e070164a3ce070170a38e070180a32e07018ca2ce07019ca28e0701aca22e0701bca1ce0701cca18e0701e0a12e0701f0a0ee070204a08e070214a04e070228a00e07023c9fce0702509f8e0702649f4e0702789f2e07028c9eee0702a09eae0702b89e8e0702d09e4e0702e89dee0703049d8e0703209cee07034c80000000000000000000000186a516627c5a89b16d2645be97171381c096272381c096273381c095273b81c096274b81c096275381c097276381c098276b81c099277381c09a277b81c09c278381c09e278381c0a0278381c0a3278381c0a6278381c0a9277b81c0ac277b81c0b0276b81c0b4276381c0b8275381c0bd273b81c0c3272b81c0ca271381c0d32883f0626f318a3a462ae118b381c0dd28bb81c0da28c381c0d628cb81c0d328cb81c0cf28d381c0cc28d381c0c928db81c0c628db81c0c328db81c0c028db81c0be28db81c0bb28db81c0b828db81c0b628d381c0b328d381c0b128d381c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨48,56,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13622 :=
  Segment.checked (readColumns 128 0x22ae0702c0a28e0702b8a26e0702b0a24e0702a8a22e0702a0a20e070298a1ee070294a1ae07028ca18e070288a14e070284a10e070280a0ce07027ca08e070278a04e0702789fee0702749fae0702749f4e0702709f0e0702709eae0702709e4e0702709dee0702709dae0702709d4e0702749cee0702749c8e0702789c09e16e27c5aea0167a8458ca215f2905d4e0703789eee070368a00e070360a0ee070354a1ae07034ca26e070344a30e07033ca3ae070334a44e07032ca4ce070328a54e070324a5ae070320a62e070320a68e070320a6ee070320a74e070320a78e070320a7ee070324a82e070324a86e070328a8ae07032ca8ee070330a90e070334a92e07033ca96e070340a98e070348a98e07034ca98e070354a98e07035ca98e070364a98e07036ca96e070374a94e01a4b9068ee91a2bb8686f31a03e46790019bc2065f121000000000072b81c0dd279381c0d327cb81c0cf27f381c0cc281b81c0ca284381c0c8286381c0c7288b81c0c528ab81c0c428d381c0c228f381c0c1291b81c0bf294381c0be296b81c0bc298b81c0bb29b381c0b929db81c0b72a0381c0b62a2b81c0b42a5381c0b22a7381c0b02a9b81c0ae2abb81c0ab2adb81c0a92afb81c0a72b1b81c0a52b3b81c0a42b5381c0a22b6b81c0a22b8381c0a12b9381c0a02bab81c0a02bc381c0a02bd381c0a12beb81c0a12bfb81c0a22c0b81c0a32c1b81c0a52c2b81c0a62c3b81c0a82c4381c0aa2c5381c0ad2c5b81c0b02c6b81c0b32c7381c0b62c7b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12788 :=
  Segment.checked (readColumns 128 0x204e0700c09fae0700bc9eee070221102f378381c0b45a21d0e2e473381c0de6b8b8db82d173b81c02d277381c02d27a381c02d27cb81c02e27f381c02e281381c02f283381c030285381c031286b81c032288381c033289b81c03428ab81c03628bb81c03728cb81c03928db81c03b28e381c03c28f381c03e28fb81c04128fb81c043290381c045290381c048290381c04a290381c04d28fb81c05028fb81c05328eb81c05628db81c05a28cb81c05d28b381c06128a381c065289381c069287b81c06d286b81c071285b81c075284b81c07a283b81c07f282b81c083281b81c088280b81c08d27fb81c09227eb81c09727e381c09c27d381c0a227c381c0a727bb81c0ad27ab81c0b2279b81c0b9278b81c0c0276b81c0c7273b81c0d220000000000000000000000060a8c5969d1692645b09716f2585c095171b81c094272b81c094273b81c094274381c095275381c095275b81c096276381c098276b81c099277381c09b277b81c09d277b81c09f277b81c0a2277b81c0a5277b81c0a8277b81c0ab277381c0af276b81c0b3275b81c0b7274b81c0bd273b81c0c2272b81c0c9271381c0d32086bdc61eed188390622e0189381c0dc289b81c0d828a381c0d528ab81c0d228ab81c0cf28b381c0cc28b381c0c928bb81c0c628bb81c0c328bb81c0c128bb81c0be28bb81c0bb28b381c0b928b381c0b628b381c0b428ab81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨56,64,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13519 :=
  Segment.checked (readColumns 128 0x8d381c0ac28d381c0aa28cb81c0a828c381c0a628bb81c0a428ab81c0a228a381c0a1289381c09f288b81c09e287b81c09d286b81c09c285b81c09b284381c09b283381c09a282381c09a280b81c09927f381c09927e381c09927cb81c09927b381c099279b81c099278381c099276b81c099275381c09a273b81c09a272381c09b2702705ba9d16ba7859e9f16328057ca2176b81c0dd27c381c0da280381c0d7283b81c0d5286b81c0d3289b81c0d128c381c0cf28e381c0cd290b81c0cc292b81c0cb294381c0ca296381c0ca297b81c0ca299381c0ca29ab81c0ca29c381c0ca29d381c0cb29e381c0cb29f381c0cc2a0381c0cd2a1381c0ce2a2381c0cf2a2b81c0d02a3381c0d22a3b81c0d32a4381c0d52a4381c0d62a4381c0d82a4381c0da2a4381c0dc2a3b81c0de2a338068ae41a1ba4682ee19f3d0676fa19bc086610b100000000000074b81c0db279b81c0d427cb81c0d127fb81c0ce282381c0cc284b81c0ca286b81c0c9289381c0c728bb81c0c528db81c0c4290381c0c2292b81c0c0294b81c0be297381c0bc299b81c0b929c381c0b729e381c0b52a0b81c0b22a3381c0b02a5381c0ad2a7b81c0aa2a9b81c0a72abb81c0a42adb81c0a12afb81c09e2b1381c09c2b3381c09b2b4b81c09a2b6381c09a2b7381c09a2b8b81c09a2ba381c09a2bb381c09b2bcb81c09c2bdb81c09d2beb81c09e2bfb81c0a02c0b81c0a22c1b81c0a42c2b81c0a62c3381c0a92c4381c0ab2c4b81c0ae2c5381c0b22c6381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13153 :=
  Segment.checked (readColumns 128 0x83381c033281381c03327e381c03227b381c089448c4ddee0702d56a89448c51c6e06b8c09be30174381c030277b81c03027ab81c03027d381c03127fb81c032281b81c032283381c033285381c034286b81c035288381c036289381c03828ab81c03928bb81c03b28cb81c03d28d381c03e28e381c04028eb81c04228f381c04528f381c04728fb81c04928fb81c04c28fb81c04e28f381c05128f381c05428eb81c05728db81c05a28cb81c05e28b381c06128a381c065288b81c069287b81c06d286381c071285381c075284381c07a283381c07e282381c083281381c088280381c08c27f381c09127e381c09627db81c09b27cb81c0a027c381c0a527bb81c0ab27ab81c0b027a381c0b6279381c0bc277b81c0c2276381c0ca272b81c0d620000000000000000000005e2a4590a0168a6c5ae9816ea585c094171b81c094273381c093274381c093275381c093275b81c094276b81c094277b81c095278381c096278b81c098279381c099279b81c09b27a381c09d27a381c0a027a381c0a327a381c0a527a381c0a9279b81c0ac278b81c0b0277b81c0b4276b81c0b9275b81c0be274381c0c4272b81c0cb289405c4e070354e2ef618c3b8632e318d381c0de28db81c0da28db81c0d628e381c0d328e381c0cf28eb81c0cc28eb81c0c928eb81c0c628eb81c0c328eb81c0c028eb81c0bd28eb81c0bb28eb81c0b828eb81c0b528e381c0b328e381c0b028db81c0ae2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨56,64,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13377 :=
  Segment.checked (readColumns 128 0x8b381c0af28ab81c0ad28ab81c0ab28a381c0a9289381c0a7288b81c0a6288381c0a4287381c0a3286b81c0a2285b81c0a0284b81c0a0283b81c09f282381c09e281381c09e280381c09e27eb81c09d27db81c09d27c381c09d27ab81c09d279b81c09d278381c09d276b81c09e275381c09e273b81c09f272381c09f2702805baa116c2885a4a4164a94580a715aab45dae0703749f2e070368a02e07035ca10e070354a1ce07034ca28e070344a32e070340a3ce070338a44e070334a4ce070330a54e070330a5ae07032ca62e07032ca68e07032ca6ee07032ca72e07032ca78e070330a7ce070330a80e070334a84e070338a88e07033ca8ce070340a8ee070344a90e07034ca92e070350a94e070354a94e07035ca96e070364a94e07036ca94e070370a92e070378a90e11a3b9868aea1a1bc0682f519f3ec6750219a42c64f1b10000000000074b81c0da27a381c0d327d381c0cf280381c0cd282b81c0cb285381c0c9287b81c0c7289b81c0c528c381c0c428eb81c0c2290b81c0c0293381c0be295b81c0bc298381c0bb29ab81c0b929cb81c0b729f381c0b42a1b81c0b22a4381c0b02a6381c0ae2a8b81c0ab2aab81c0a92acb81c0a62aeb81c0a32b0b81c0a12b2b81c09f2b4381c09e2b5b81c09d2b7381c09c2b8b81c09c2ba381c09c2bb381c09c2bcb81c09c2bdb81c09d2bf381c09e2c0381c09f2c1381c0a12c2381c0a22c3381c0a42c4381c0a62c4b81c0a92c5b81c0ac2c6381c0af2c6b81c0b22c7b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13101 :=
  Segment.checked (readColumns 128 0x83381c030281381c03027e381c088440bcdece07021d0e2e377b81c0ca652d16887438b95c6e06b0b49bc2d174381c02d277b81c02d27ab81c02d27d381c02e27f381c02f281381c02f283381c030284b81c031286381c032287b81c033288b81c03528a381c03628b381c03828bb81c03a28cb81c03b28d381c03d28db81c03f28e381c04228e381c04428eb81c04628eb81c04928e381c04c28e381c04e28db81c05128d381c05428c381c05828b381c05b28a381c05f289381c062288381c066286b81c06a285b81c06f284b81c073283b81c077283381c07c282381c081281381c086280b81c08a27fb81c08f27f381c09427e381c09a27db81c09f27d381c0a427c381c0a927bb81c0af27ab81c0b4279b81c0bb278b81c0c1276b81c0ca273381c0d620000000000000000000005caa458c9f167a685aa9716da545c093171b81c092272b81c092273b81c092274b81c092275b81c092276381c093277381c094277b81c095278381c097278b81c098279381c09a279b81c09c279b81c09f279b81c0a1279b81c0a4279381c0a8278b81c0ab278381c0af277381c0b3276381c0b8275381c0bd273b81c0c3272b81c0cb271381c0d52893e4628f118ab9862ae018b381c0dc28bb81c0d828c381c0d528c381c0d228c381c0cf28cb81c0cb28cb81c0c828cb81c0c628cb81c0c328cb81c0c028cb81c0bd28cb81c0bb28cb81c0b828c381c0b628c381c0b428bb81c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨56,64,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13865 :=
  Segment.checked (readColumns 128 0x230e0702b8a30e0702b0a2ee0702a4a2ce07029ca2ae070294a28e070290a26e070288a22e070280a20e07027ca1ce070274a1ae070270a16e07026ca12e070268a0ee070264a0ae070264a04e070260a00e0702609fae07025c9f4e07025c9f0e07025c9eae07025c9e4e07025c9dee07025c9d8e07025c9d2e07025c9cce0702609c4e0702609be9916ca645a49a164a6c5829c176b81c0dd5b280df0e070368a02e07035ca10e070350a1ce070348a28e07033ca32e070334a3ae07032ca44e070324a4ce070320a54e07031ca5ae070318a62e070314a68e070314a6ee070314a74e070314a78e070314a7ee070318a82e070318a86e07031ca8ae070320a8ee070324a90e07032ca94e070330a96e070338a98e07033ca98e070344a9ae07034ca9ae070354a9ae07035ca98e070364a98e07036ca96e070374a94e01a439068ee91a23b8684f319fbe86770019ac2465b14100000000074b81c0da279381c0d327c381c0cf27eb81c0cd281381c0cb283381c0c9285b81c0c8287b81c0c6289b81c0c528c381c0c428e381c0c2290b81c0c1292b81c0bf295381c0bd297b81c0bc29a381c0ba29cb81c0b829f381c0b62a1381c0b42a3b81c0b22a6381c0b02a8381c0ad2aa381c0ab2acb81c0a82ae381c0a62b0381c0a32b2381c0a22b3b81c0a12b5381c0a02b6b81c09f2b7b81c09f2b9381c09f2bab81c09f2bbb81c0a02bcb81c0a02be381c0a12bf381c0a32c0381c0a42c1381c0a62c1b81c0a82c2b81c0aa2c3b81c0ad2c4381c0b02c4b81c0b32c5b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12786 :=
  Segment.checked (readColumns 128 0x83381c034280b81c03327e381c08a450ccdece0702251232377381c0b55aa251231471b81ae3126f8c45d0e0700c49dee0700c49eae0700c49f4e0700c49fee0700c4a06e0700c8a0ee0700cca16e0700d0a1ce0700d4a22e0700d8a28e0700dca2ce0700e4a32e0700e8a36e0700f0a38e0700f8a3ce0700fca40e070104a42e070110a44e070118a46e070120a46e07012ca46e070134a46e070140a46e07014ca44e070158a42e070164a3ee070170a38e070180a32e07018ca2ee07019ca28e0701aca22e0701bca1ce0701cca18e0701e0a12e0701f0a0ee070204a08e070214a04e070228a00e07023c9fce0702509f8e0702649f4e0702789f0e07028c9eee0702a49eae0702b89e6e0702d09e2e0702ec9dce0703089d6e0703289cae07035880000000000000000000000018aa71672845aa9e16da6c5c09a171381c099272381c099273381c099274381c099274b81c099275381c09a276381c09b276b81c09d277381c09e277381c0a0277b81c0a2277b81c0a5277b81c0a8277b81c0ab277b81c0ae277381c0b1276381c0b5275b81c0ba274b81c0bf273b81c0c5272381c0cc271381c0d5287be4622f1189398628e018ab81c0dc28b381c0d928bb81c0d528bb81c0d228c381c0cf28cb81c0cb28cb81c0c828cb81c0c528d381c0c228d381c0c028d381c0bd28d381c0ba28d381c0b728d381c0b528cb81c0b228cb81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨56,64,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13703 :=
  Segment.checked (readColumns 128 0x228e0702c4a26e0702bca26e0702b4a24e0702aca22e0702a4a20e07029ca1ee070294a1ae070290a18e070288a14e070284a12e070280a0ee07027ca0ae070278a06e070274a02e0702709fce0702709f8e0702709f2e07026c9eee07026c9e8e07026c9e2e07026c9dee07026c9d8e07026c9d2e07026c9cce0702709c6e0702709be9d16da785aa9f166a80588a115e28c5dae0703749f2e070368a04e07035ca12e070350a1ee070348a2ae070340a34e070338a3ee070330a46e070328a4ee070324a56e070320a5ee07031ca64e07031ca6ce070318a72e070318a76e07031ca7ce07031ca82e07031ca86e070320a8ae070324a8ee070328a92e07032ca94e070330a98e070334a9ae07033ca9ce070340a9ce070348a9ee070350a9ee070358a9ee070360a9ce070368a9ce070370a9ae070378a98e11a5b98692ea1a3bc0688f51a0bec67b0219c42866115100000000074b81c0d9279b81c0d227cb81c0ce27f381c0cb281b81c0c9284381c0c7286381c0c6288381c0c428ab81c0c328cb81c0c228f381c0c0291381c0bf293b81c0bd296381c0bc298381c0ba29ab81c0b929d381c0b729fb81c0b62a2381c0b42a4b81c0b22a7381c0b02a9381c0ae2abb81c0ac2adb81c0a92afb81c0a72b1b81c0a52b3381c0a42b4b81c0a32b6381c0a22b7b81c0a12b9381c0a12bab81c0a12bbb81c0a12bd381c0a12be381c0a22bf381c0a22c0b81c0a42c1b81c0a52c2b81c0a72c3381c0a82c4381c0ab2c5381c0ad2c5b81c0b02c6381c0b32c7381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12734 :=
  Segment.checked (readColumns 128 0x20ce0700c4a02e0700c09f8e070221103037b381c088440bcddee07032994b45a21d0e2e571b81ac2e26f0b85d0e0700b89dee0700b89e8e0700b89f4e0700b89fce0700b8a06e0700bca0ee0700c0a14e0700c4a1ae0700c8a20e0700cca26e0700d0a2ae0700d8a2ee0700dca32e0700e4a36e0700eca3ae0700f4a3ce0700fca3ee070104a40e07010ca40e070114a42e070120a42e070128a40e070134a40e070140a3ee07014ca3ae070158a36e070168a32e070174a2ee070184a28e070194a24e0701a4a1ee0701b4a1ae0701c4a16e0701d8a12e0701e8a0ce0701fca08e07020ca04e070220a02e0702349fee0702489fae07025c9f6e0702749f4e0702889f0e07029c9ece0702b49e8e0702cc9e4e0702e49e0e0703049d8e0703249cae070354800000000000000000000000186a5166a7c5a89c16d2685be99171381c098272381c097272b81c097273b81c097274381c098275381c099275b81c09a276381c09b276b81c09d277381c09f277381c0a1277381c0a4277381c0a6277381c0a9277381c0ad276b81c0b1276381c0b5275381c0b9274b81c0be273b81c0c4272381c0cb271381c0d5283bfc616f5186ba861ee2188381c0de288b81c0db289381c0d8289b81c0d4289b81c0d128a381c0ce28ab81c0cb28ab81c0c828ab81c0c528ab81c0c328b381c0c028b381c0bd28ab81c0bb28ab81c0b828ab81c0b628ab81c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨48,56,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13115 :=
  Segment.checked (readColumns 128 0x224e0702c8a22e0702c0a20e0702b8a1ee0702b0a1ce0702a8a1ae0702a4a16e0702a0a14e070298a10e070298a0ae070294a06e070290a02e0702909fee07028c9f8e07028c9f4e07028c9eee07028c9eae07028c9e4e07028c9dee07028c9d8e0702909d4e0702909cee0702949c8e0702949c0a616f29c5b2a916a2a859aad1612c4401d4e0703789eee070368a00e070360a0ee070358a1ae070350a26e070348a30e070344a3ae070340a44e07033ca4ce070338a52e070338a5ae070334a60e070334a68e070334a6ee070334a72e070338a78e070338a7ce07033ca80e07033ca84e070340a88e070344a8ce070348a8ee07034ca90e070354a92e070358a94e07035ca94e070364a94e07036ca94e070370a92e070378a92e11a439468cea1a23bc684f419fbec6770119b42865917100000000000073381c0dd279b81c0d327d381c0cf280b81c0cc283381c0ca285b81c0c8288381c0c628ab81c0c428d381c0c228fb81c0c1291b81c0bf294381c0bd296b81c0bb299381c0ba29bb81c0b829e381c0b62a0b81c0b42a2b81c0b22a5381c0b02a7b81c0ae2a9b81c0ac2ac381c0a92ae381c0a72b0381c0a52b2381c0a32b4381c0a12b5b81c0a02b7381c09f2b8b81c09e2ba381c09e2bbb81c09d2bcb81c09e2be381c09e2bf381c09e2c0b81c09f2c1b81c0a02c2b81c0a22c3b81c0a32c4b81c0a52c5b81c0a72c6381c0a92c7381c0ac2c7b81c0af2c8b81c0b22c9381c0b52c9b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13109 :=
  Segment.checked (readColumns 128 0x204e0700b09fae0700b09eee0702190c2b378381c0b359a150a2a473381c0de6b8a8db82a173b81c02a277381c02a27a381c02a27cb81c02b27eb81c02b280b81c02c282b81c02d284381c02e285b81c02f287381c030288381c032289381c03328a381c03528b381c03728bb81c03928c381c03b28cb81c03d28d381c03f28d381c04128d381c04428d381c04628cb81c04928cb81c04c28c381c04f28bb81c05228b381c05528a381c058289381c05c288381c060287381c064286b81c068285b81c06c284b81c071284381c075283381c07a282b81c07f281b81c084281381c089280b81c08e27fb81c09327f381c09827eb81c09d27e381c0a227d381c0a827cb81c0ad27c381c0b327b381c0b9279b81c0bf277b81c0c7274b81c0d220000000000000000000059aa45849d165a5c5a49416c2445ba8f1702385c6e0702389cce0702349d0e0702349d2e0702389d6e0702389dae07023c9dce0702409dee0702449e2e07024c9e2e0702549e4e07025c9e6e0702649e6e0702709e6e0702789e6e0702849e4e0702949e2e0702a09e0e0702b09dce0702c49d8e0702d89d4e0702ec9d0e0703049cae0703209c4e070348a19011883d8622ed189390626e0189b81c0dc28a381c0d828ab81c0d528ab81c0d228b381c0cf28b381c0cc28b381c0c928b381c0c728b381c0c428b381c0c128ab81c0bf28ab81c0bd28ab81c0ba28a381c0b828a381c0b6289b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨48,52,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13550 :=
  Segment.checked (readColumns 128 0x21ee0702d0a1ce0702cca18e0702c4a16e0702bca14e0702b8a12e0702b0a0ee0702aca0ae0702a8a06e0702a4a02e0702a49fee0702a09fae0702a09f6e07029c9f0e07029c9ece07029c9e8e0702989e2e0702989dee0702989d8e0702989d4e07029c9cee07029c9cae07029c9c4e0702a09bea916e2a85b0ab16a2b059eae163ac4401e2e0703689f8e07035ca08e070350a16e070348a22e070344a2ee07033ca38e070338a40e070334a4ae070334a52e070330a5ae070330a60e070330a68e070330a6ee070330a74e070330a78e070334a7ee070334a82e070338a86e07033ca8ae070340a8ee070344a90e070348a94e07034ca96e070350a98e070358a98e07035ca9ae070364a9ae07036ca98e070374a98e01a5b88694e61a4bac68ef01a2bd4684fb19f4086730a198c54400001369414e2445388f14da385328d14ba3052a8c177381c0d527c381c0cf27fb81c0cb282b81c0c8285b81c0c5288381c0c328ab81c0c228d381c0c028fb81c0be292381c0bc294b81c0bb297381c0b9299b81c0b729bb81c0b629e381c0b42a0b81c0b22a3381c0b02a5b81c0ae2a7b81c0ac2aa381c0aa2ac381c0a82aeb81c0a62b0b81c0a42b2b81c0a22b4381c0a02b6381c09e2b7b81c09d2b9381c09c2bab81c09c2bc381c09b2bdb81c09b2bf381c09b2c0381c09b2c1b81c09c2c2b81c09d2c3b81c09e2c4b81c09f2c5b81c0a12c6b81c0a32c7b81c0a52c8381c0a72c9381c0aa2c9b81c0ad2ca381c0b02cab81c0b42cb381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13585 :=
  Segment.checked (readColumns 128 0x206e0700a49fce0700a09f0e0702110828378b81c0b2592110827473b81c0dc6d09cdc4e07009c9d6e07009c9e4e07009c9eee07009c9f8e0700a0a00e0700a0a08e0700a4a10e0700a8a16e0700aca1ce0700b0a22e0700b4a26e0700bca2ae0700c0a2ee0700c8a30e0700d0a32e0700d8a34e0700e0a36e0700e8a36e0700f0a38e0700f8a36e070104a36e07010ca36e070118a34e070124a32e070130a30e07013ca2ee070148a2ae070158a28e070164a24e070174a20e070184a1ee070194a1ae0701a8a18e0701b8a16e0701cca12e0701dca10e0701f0a0ee070204a0ae070218a08e07022ca06e070240a04e070254a02e07026ca00e0702809fee0702949fae0702ac9f6e0702c49f2e0702dc9ece0702f89e4e0703189d6e070344800000000000000000015ca915fa6c59095167a445aa8f16da345c08b171381c08a272b81c08a273b81c08a274b81c08a275b81c08a276b81c08b277b81c08c278381c08d278b81c08f279381c090279b81c09227a381c09427ab81c09727ab81c09a27ab81c09c27ab81c0a027a381c0a3279b81c0a7279381c0ab278b81c0af277b81c0b4276381c0ba275381c0c0273b81c0c7272381c0d12883d8622ee189398624e1189b81c0de28a381c0db28a381c0d828a381c0d528a381c0d228a381c0cf28a381c0cd28a381c0ca28a381c0c828a381c0c5289b81c0c3289b81c0c0289381c0be289381c0bc288b81c0ba288381c0b8288381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨52,56,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13556 :=
  Segment.checked (readColumns 128 0x87b81c0b5286b81c0b3286381c0b1285b81c0b0285381c0ae284b81c0ad283b81c0ab283381c0aa282381c0a9281381c0a8280381c0a827f381c0a727db81c0a727cb81c0a627bb81c0a627ab81c0a6279381c0a6278381c0a6276b81c0a6275b81c0a6274381c0a6273381c0a6271b81c0a72702a05baa816d2a45acab168ab0596ae160ac841d4e0703709f0e070360a02e070354a10e07034ca1ee070344a2ae070340a34e070338a3ee070334a48e070334a50e070330a58e070330a5ee07032ca66e07032ca6ce07032ca72e07032ca78e070330a7ee070330a82e070334a86e070338a8ae07033ca8ee070340a92e070344a94e070348a96e07034ca98e070350a9ae070358a9ce07035ca9ce070364a9ce07036ca9ce070374a9ae01a6388696e71a53b0690f11a2bd8684fc19fc0c6750b198c584000001329314c2445308f14b23c5268f173381c0dc27a381c0d127e381c0cc281b81c0c9284381c0c6286b81c0c4289b81c0c228bb81c0c028e381c0bf290b81c0bd293381c0bb295b81c0ba298381c0b829ab81c0b629d381c0b429f381c0b32a1b81c0b12a4381c0af2a6b81c0ad2a9381c0ab2ab381c0a92ad381c0a72af381c0a52b1b81c0a32b3381c0a12b5381c09f2b6b81c09e2b8b81c09d2ba381c09c2bbb81c09b2bd381c09b2be381c09b2bfb81c09b2c0b81c09c2c2381c09c2c3381c09d2c4381c09f2c5381c0a02c6381c0a22c7381c0a42c7b81c0a62c8b81c0a92c9381c0ac2ca381c0af2cab81c0b22cb381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13558 :=
  Segment.checked (readColumns 128 0x20ae0700a4a00e0700a49f6e070211082837a381c0844209cdd6e07032592b259211082756e09c5d0e07009c9dee07009c9eae07009c9f4e0700a09fce0700a0a04e0700a4a0ce0700a8a14e0700aca1ae0700b0a1ee0700b4a24e0700b8a28e0700c0a2ce0700c4a30e0700cca32e0700d4a34e0700dca36e0700e4a36e0700eca38e0700f4a38e0700fca38e070108a36e070114a36e07011ca34e070128a32e070134a30e070144a2ce070150a28e070160a26e07016ca22e07017ca20e07018ca1ce07019ca1ae0701b0a16e0701c0a14e0701d4a10e0701e8a0ee0701f8a0ce07020ca0ae070220a08e070238a04e07024ca02e070260a00e0702749fee07028c9fce0702a09f8e0702b89f4e0702d09f0e0702ec9e8e07030c9dee07033080000000000000000000160a816026c592961682485ac9016da385c08c171b81c08c272b81c08b274381c08b275381c08c275b81c08c276b81c08d277b81c08e278381c08f278b81c091279381c092279b81c09427a381c09727a381c09927ab81c09c27a381c09f27a381c0a2279b81c0a6279381c0aa278b81c0ae277b81c0b3276b81c0b8275b81c0be274381c0c4272b81c0cd286bedc0db2883c4622e8189388624e0189b81c0db289b81c0d8289b81c0d628a381c0d328a381c0d028a381c0cd28a381c0cb28a381c0c8289b81c0c6289b81c0c3289b81c0c1289381c0bf289381c0bd288b81c0bb288381c0b8287b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨48,56,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13466 :=
  Segment.checked (readColumns 128 0x88381c0b3287b81c0b1287b81c0af287381c0ad286b81c0ac286381c0aa285381c0a8284b81c0a7283b81c0a6283381c0a5282381c0a4281381c0a3280381c0a227eb81c0a227db81c0a127cb81c0a127b381c0a127a381c0a1278b81c0a1277381c0a1276381c0a1274b81c0a1273381c0a2271b81c0a227028c5b8a416c2945a2a6164aa057eaa159ac45d4e0703789eee070368a00e07035ca10e070354a1ce07034ca28e070344a32e07033ca3ce070338a46e070330a4ee07032ca56e070328a5ee070328a64e070324a6ae070324a72e070324a76e070324a7ce070324a82e070328a86e070328a8ae07032ca8ee070330a92e070334a94e070338a96e070340a9ae070344a9ce07034ca9ce070350a9ce070358a9ce070360a9ce070368a9ce070370a9ae070378a98e11a5b94692ea1a43bc68af51a13ec67d0119d424665131000000000072b81c0dd279381c0d227d381c0ce27fb81c0cb282381c0c8284b81c0c6287381c0c5289381c0c328bb81c0c228db81c0c0290381c0bf292b81c0bd295381c0bc297381c0bb299b81c0b929c381c0b829eb81c0b62a1381c0b52a3b81c0b32a6381c0b12a8b81c0b02aab81c0ae2ad381c0ac2af381c0aa2b1381c0a82b3381c0a62b4b81c0a52b6381c0a42b7b81c0a32b9381c0a32bab81c0a22bc381c0a22bd381c0a22beb81c0a22bfb81c0a32c1381c0a32c2381c0a42c3381c0a62c4381c0a72c5381c0a92c5b81c0ab2c6b81c0ad2c7381c0b02c8381c0b32c8b81c0b62c9381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 12723 :=
  Segment.checked (readColumns 128 0x81381c02d27eb81c02c27bb81c086430b0de0e0702cd6686430ad1cce070379ae2b36e0a85cce0700a89dce0700a89e8e0700a89f2e0700ac9fce0700aca04e0700b0a0ce0700b4a12e0700b8a18e0700bca1ee0700c0a24e0700c4a28e0700cca2ce0700d0a30e0700d8a34e0700e0a36e0700e8a38e0700f0a3ae0700f8a3ae070100a3ce07010ca3ce070114a3ce070120a3ae070128a3ae070134a38e070140a34e070150a32e07015ca2ee07016ca28e070178a24e070188a20e070198a1ce0701aca18e0701bca14e0701cca12e0701e0a0ee0701f4a0ae070204a06e070218a04e07022ca00e0702409fee0702589fae07026c9f8e0702809f4e0702989f0e0702ac9eee0702c49e8e0702e09e4e0702fc9dce07031c9d0e07034880000000000000000000000180a21652705a29816ba585b89417024c5c6e07024c9c8e07024c9cce07024c9d0e07024c9d2e0702509d4e0702549d6e0702589d8e0702609dae0702649dce0702709dce0702789dce0702849dce07028c9dce07029c9dce0702a89dae0702b89d8e0702c89d6e0702dc9d2e0702f09cee0703089cae0703249c4e07034880210f31853a0618e2186b81c0de287381c0db287b81c0d8288381c0d5288b81c0d2288b81c0cf289381c0cc289381c0c9289381c0c7289381c0c4289381c0c1289381c0bf289381c0bc289381c0ba288b81c0b8288b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨48,52,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13854 :=
  Segment.checked (readColumns 128 0x21ae0702d8a18e0702d0a16e0702c8a14e0702c4a12e0702bca0ee0702b4a0ce0702b0a0ae0702aca06e0702a4a04e0702a0a00e07029c9fce0702989f8e0702989f4e0702949f0e0702949eae0702909e6e0702909e2e0702909dce0702909d8e0702909d2e0702909cee0702909c8e0702909c4e0702909bea516e2985b0a6169a9c59aa91622a8576ad178b81c0da27e381c0d7282381c0d4286381c0d2289381c0d028c381c0ce28eb81c0cc291381c0cb293381c0ca295381c0c9297381c0c8299381c0c829ab81c0c829c381c0c829e381c0c829f381c0c82a0b81c0c82a1b81c0c92a3381c0ca2a4381c0cb2a5381c0cc2a5b81c0cd2a6b81c0ce2a7381c0cf2a7b81c0d12a8381c0d22a8381c0d42a8b81c0d62a8b81c0d82a8b81c0da2a8381c0dc2a838069ee21a6b9c698eb1a53c0690f61a2bec6830219e42866b131000000000076b81c0d527bb81c0cd27f381c0c9282381c0c6284b81c0c4287381c0c2289b81c0c028bb81c0bf28e381c0bd290b81c0bc292b81c0bb295381c0b9297b81c0b829a381c0b729cb81c0b529f381c0b42a1b81c0b22a4381c0b12a6b81c0af2a8b81c0ae2ab381c0ac2ad381c0aa2afb81c0a92b1b81c0a72b3381c0a52b5381c0a42b6b81c0a32b8b81c0a22ba381c0a12bbb81c0a02bcb81c0a02be381c09f2bfb81c09f2c0b81c0a02c2381c0a02c3381c0a12c4381c0a22c5381c0a32c6381c0a52c7381c0a72c7b81c0a92c8b81c0ab2c9381c0ae2c9b81c0b12cab81c0b52cb381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13212 :=
  Segment.checked (readColumns 128 0x206e0700a89fce0700a49f0e0702110828378b81c0b2592110828473b81c0dd6d09cdc4e07009c9d6e07009c9e2e07009c9eee07009c9f8e0700a0a02e0700a0a0ae0700a4a12e0700a8a18e0700aca1ee0700b0a24e0700b4a28e0700b8a2ee0700c0a32e0700c4a34e0700cca38e0700d4a3ae0700dca3ce0700e4a3ee0700eca3ee0700f4a3ee070100a3ee070108a3ee070114a3ce070120a3ce07012ca3ae070138a36e070144a34e070150a30e070160a2ce070170a28e070180a24e070190a22e0701a0a1ee0701b0a1ae0701c4a16e0701d4a14e0701e8a10e0701fca0ee070210a0ae070224a08e070238a04e07024ca02e0702649fee0702789fce0702909f8e0702a49f4e0702bc9f0e0702d89eae0702f49e2e0703189d6e070344800000000000000000000017c9f16426459e9516aa485b49116fa405c4e07023c9c8e07023c9cce07023c9d0e07023c9d2e0702409d6e0702449d8e0702489dae07024c9dce0702549dee07025c9e0e0702649e0e0702709e0e0702789e0e0702849e0e0702949e0e0702a09dee0702b09dce0702c09dae0702d49d6e0702ec9d2e0703049cee0703209c8e070348a0cfc184bc8616e918639061ae0187381c0dd287381c0da287b81c0d7287b81c0d5288381c0d2288381c0cf288381c0cd288381c0ca288381c0c8288381c0c5288381c0c3287b81c0c1287b81c0be287381c0bc287381c0ba286b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨52,56,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13887 :=
  Segment.checked (readColumns 128 0x218e0702dca16e0702d4a16e0702cca14e0702c4a12e0702bca10e0702b8a0ce0702b0a0ae0702aca06e0702a8a04e0702a0a00e07029c9fee0702989fae0702989f4e0702949f0e0702909ece0702909e8e0702909e4e07028c9dee07028c9dae07028c9d4e07028c9d0e07028c9cae07028c9c6e0702909c0a416ea945b2a516aa9859ea71642a457eab175b81c0dc27c381c0d8280b81c0d5284b81c0d2288381c0d028b381c0ce28db81c0cd290381c0cb292b81c0ca294b81c0c9296b81c0c8298b81c0c829a381c0c729c381c0c729db81c0c729f381c0c72a0b81c0c82a1b81c0c82a2b81c0c92a4381c0ca2a5381c0ca2a5b81c0cc2a6b81c0cd2a7381c0ce2a8381c0cf2a8b81c0d12a8b81c0d32a9381c0d42a9381c0d62a9381c0d82a9381c0db2a8b81c0dd2a8b806a0e31a739c69aec1a5bc4690f71a2bf06850319ec2c66d14100000000073381c0db27a381c0d027db81c0cb280b81c0c7283b81c0c5285b81c0c3288381c0c128ab81c0bf28cb81c0be28f381c0bc291b81c0bb293b81c0ba296381c0b8298b81c0b729b381c0b629db81c0b42a0381c0b32a2b81c0b12a5381c0b02a7b81c0ae2a9b81c0ad2ac381c0ab2ae381c0a92b0381c0a82b2381c0a62b4381c0a42b6381c0a32b7b81c0a22b9381c0a12bab81c0a02bc381c0a02bdb81c0a02beb81c09f2c0381c0a02c1381c0a02c2b81c0a12c3b81c0a22c4b81c0a32c5b81c0a42c6b81c0a62c7381c0a82c8381c0aa2c8b81c0ad2c9b81c0b02ca381c0b32cab81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13173 :=
  Segment.checked (readColumns 128 0x82b81c02a280381c02927d381c085428a4de8e0702c96484420a11d6e07032592b259211082856e09c5cee07009c9dee07009c9eae07009c9f4e0700a09fee0700a0a06e0700a0a0ee0700a4a14e0700a8a1ce0700aca22e0700b0a26e0700b8a2ce0700bca30e0700c0a34e0700c8a36e0700d0a3ae0700d8a3ce0700e0a3ce0700e8a3ee0700f0a3ee0700f8a3ee070104a3ee070110a3ee070118a3ce070124a3ae070130a38e07013ca34e07014ca32e070158a2ee070168a2ae070178a26e070188a22e070198a20e0701a8a1ce0701b8a18e0701cca14e0701e0a12e0701f0a0ee070204a0ce070218a08e07022ca06e070244a02e070258a00e07026c9fce0702849fae07029c9f6e0702b49f2e0702cc9ece0702e89e6e0703089dce0703308000000000000000000000017ea01642685a09616b2505b6921702445c4e0702449c8e0702409cce0702449d0e0702449d4e0702489d6e07024c9d8e0702509dae0702549dce07025c9dee0702649dee07026c9e0e0702789e0e0702849e0e0702909e0e07029c9dee0702ac9dce0702bc9dae0702d09d6e0702e49d4e0702f89d0e0703149cae0703349c0db183bd4612ec185b98618e1186b81c0de286b81c0db287381c0d8287b81c0d6287b81c0d3287b81c0d0287b81c0ce287b81c0cb287b81c0c9287b81c0c6287b81c0c4287b81c0c1287b81c0bf287381c0bd287381c0bb286b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨56,64,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13199 :=
  Segment.checked (readColumns 128 0x89381c0b3288b81c0b1288381c0af287b81c0ad287381c0ab286b81c0a9286381c0a8285381c0a7284b81c0a5283b81c0a4282b81c0a4281b81c0a3280381c0a227f381c0a227db81c0a227cb81c0a227b381c0a127a381c0a1278b81c0a2277381c0a2276381c0a2274b81c0a3273381c0a3271b81c0a42702945baa616c29c5a6a9165aac580af10076b81c0dd27cb81c0d9281381c0d7284b81c0d5287b81c0d328ab81c0d128d381c0d028fb81c0cf291b81c0ce293b81c0cd295b81c0cd297b81c0cc299381c0cc29ab81c0cc29c381c0cc29db81c0cc29f381c0cd2a0381c0ce2a1381c0ce2a2381c0cf2a3381c0d02a4381c0d12a4b81c0d22a5381c0d32a5b81c0d52a6381c0d62a6b81c0d82a6b81c0d92a6b81c0db2a6381c0dd2a6380696e21a539c690ec1a33c4686f61a03f06790319bc306591a10000000000075381c0da27a381c0d227db81c0ce280b81c0cb283381c0c9285b81c0c7288381c0c528ab81c0c428cb81c0c228f381c0c0291b81c0bf294381c0bd296b81c0bb298b81c0b929b381c0b729db81c0b62a0381c0b42a2b81c0b22a5381c0b02a7381c0ae2a9b81c0ac2abb81c0a92adb81c0a72b0381c0a52b1b81c0a32b3b81c0a12b5b81c0a02b7381c09f2b8b81c09e2ba381c09e2bb381c09e2bcb81c09e2be381c09e2bf381c09f2c0381c09f2c1b81c0a02c2b81c0a22c3b81c0a32c4b81c0a52c5381c0a72c6381c0a92c7381c0ac2c7b81c0af2c8381c0b22c8b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13058 :=
  Segment.checked (readColumns 128 0x83381c02e281381c02d27e381c086430b0dece0702190c2b377b81c0ca652cd6686430ad5c6e06b0a89bc2a174381c02a277b81c02a27a381c02a27cb81c02b27f381c02c281381c02c282b81c02d284b81c02e286381c02f287381c031288b81c032289b81c03328ab81c03528b381c03728bb81c03928cb81c03b28cb81c03d28d381c03f28d381c04128d381c04428d381c04628d381c04928cb81c04c28cb81c04f28c381c05228b381c05528a381c059289381c05c288381c060287381c064286b81c068285b81c06c284b81c071284381c075283381c07a282381c07f281b81c084281381c089280381c08e27fb81c09327f381c09827e381c09d27db81c0a227d381c0a827c381c0ad27bb81c0b327ab81c0b9279381c0c1277381c0c9273381c0d520000000000000000000005b2a85889e166a645a69616ca4c5be92171381c091272381c091273381c090274381c091275381c091275b81c092276b81c093277381c094277b81c095278381c097278b81c099279381c09b279381c09e279381c0a0279381c0a3278b81c0a7278381c0aa277b81c0ae277381c0b2276381c0b7275381c0bd273b81c0c3272b81c0ca271381c0d52863f461cf4187ba8622e2189381c0de289381c0db289b81c0d728a381c0d428a381c0d128a381c0ce28ab81c0cb28ab81c0c828ab81c0c628ab81c0c328ab81c0c028a381c0be28a381c0bb28a381c0b9289b81c0b7289b81c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨56,64,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13015 :=
  Segment.checked (readColumns 128 0x21ae0702d8a18e0702d0a16e0702cca14e0702c4a12e0702bca10e0702b4a0ee0702b0a0ce0702aca08e0702a8a04e0702a4a00e0702a09fce07029c9f8e07029c9f2e07029c9eee0702989e8e0702989e4e0702989dee0702989dae07029c9d4e07029c9cee0702a09c8e0702a09c4e0702a49beaa16daac5aead1692bc594b21000077381c0dd27d381c0d9281381c0d7285381c0d5288381c0d328b381c0d228db81c0d0290381c0cf292381c0cf294b81c0ce296b81c0ce298381c0cd29a381c0cd29bb81c0cd29d381c0cd29eb81c0cd2a0381c0ce2a1381c0ce2a2381c0cf2a3381c0d02a4381c0d12a5381c0d22a5b81c0d32a6b81c0d42a7381c0d52a7381c0d72a7b81c0d82a7b81c0da2a7b81c0dc2a7b81c0de2a738069ae31a63a0694ed1a43c868cf71a1bf467f0419d4346631910000000000075381c0d927ab81c0d127e381c0cd281381c0ca283b81c0c8286381c0c6288b81c0c428b381c0c228db81c0c028fb81c0bf292381c0bd294b81c0bb297381c0b9299b81c0b829c381c0b629eb81c0b52a1381c0b32a3b81c0b12a6381c0af2a8381c0ad2aab81c0ac2acb81c0aa2af381c0a82b1381c0a62b3381c0a42b5381c0a22b6b81c0a12b8381c0a12b9b81c0a02bb381c0a02bcb81c09f2be381c09f2bf381c0a02c0b81c0a02c1b81c0a12c2b81c0a22c4381c0a32c5381c0a42c5b81c0a62c6b81c0a82c7b81c0aa2c8381c0ac2c9381c0af2c9b81c0b22ca381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12995 :=
  Segment.checked (readColumns 128 0x83381c02b281381c02a27e381c085428a4dece0702c96484420a11dee07032592b2592110828571b81ac2726f09c5cee07009c9dce07009c9e8e0700a09f2e0700a09fae0700a4a02e0700a4a0ae0700a8a10e0700aca16e0700b0a1ae0700b8a20e0700bca24e0700c0a26e0700c8a2ae0700d0a2ce0700d8a2ee0700e0a30e0700e8a30e0700f0a30e0700f8a30e070104a30e070110a30e070118a2ee070124a2ce070130a2ce07013ca28e07014ca26e070158a22e070168a1ee070178a1ce070188a18e070198a16e0701a8a12e0701bca10e0701cca0ce0701e0a0ae0701f4a08e070208a06e07021ca04e070230a00e0702449fee0702589fce0702709fae0702849f8e0702989f4e0702b09f2e0702c89ece0702e09e6e0703009dee0703209cee070354800000000000000000000164aa161278596981692545b09216ea445c090171b81c08f272b81c08f273b81c08f274b81c090275b81c090276381c091276b81c093277b81c094277b81c096278381c098278b81c09a278b81c09c278b81c09f278b81c0a2278381c0a6277b81c0a9277381c0ad276b81c0b2275b81c0b7274b81c0bc273b81c0c2272b81c0ca271381c0d42083be8612ef185b98618e0186b81c0dd287381c0da287b81c0d7287b81c0d4288381c0d1288381c0ce288381c0cc288381c0c9288381c0c6288381c0c4288381c0c1287b81c0bf287b81c0bd287381c0bb287381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)

def b16 : Box := ⟨56,64,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 128 13529 :=
  Segment.checked (readColumns 128 0x87b81c0b5287b81c0b3287381c0b0286b81c0af286381c0ad286381c0ab285381c0a9284b81c0a8284381c0a6283381c0a5282b81c0a4281b81c0a3280b81c0a227fb81c0a127eb81c0a127d381c0a027c381c0a027ab81c0a0279b81c09f278381c09f277381c09f275b81c0a0274381c0a0272b81c0a0271381c0a126fa885b6a216b28c59ea5163a9857aa91076b81c0dd27cb81c0d9281381c0d7284b81c0d4288381c0d228b381c0d028db81c0ce290381c0cd292381c0cc294b81c0ca296b81c0c9298381c0c929a381c0c829bb81c0c829d381c0c829eb81c0c82a0381c0c82a1381c0c92a2b81c0c92a3b81c0ca2a4b81c0cb2a5b81c0cc2a6381c0cd2a7381c0ce2a7b81c0d02a8381c0d12a8381c0d32a8b81c0d52a8b81c0d72a8b81c0d92a8b81c0db2a8381c0dd2a7b8069ce31a6b9c696ec1a4bc468ef71a1bf46810319dc2c66716100000000074b81c0d927a381c0d127d381c0cd280381c0ca282381c0c8284b81c0c6286b81c0c4289381c0c328b381c0c128db81c0c028fb81c0be292381c0bd294b81c0bc296b81c0ba299381c0b929bb81c0b829e381c0b62a0b81c0b52a3381c0b32a5b81c0b12a8381c0b02aab81c0ae2acb81c0ac2aeb81c0aa2b0b81c0a82b2b81c0a72b4b81c0a52b6381c0a42b7b81c0a42b9381c0a32bab81c0a22bbb81c0a22bd381c0a22beb81c0a22bfb81c0a32c0b81c0a42c1b81c0a52c2b81c0a62c3b81c0a72c4b81c0a92c5b81c0ab2c6b81c0ad2c7381c0b02c7b81c0b32c8b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c128 : Segment b16 128 256 12660 :=
  Segment.checked (readColumns 128 0x20ce0700b8a02e0700b49f8e07021d0e2d37b381c086430b0ddee07032994b359a190c2b571b81ac2b26f0ac5cee0700ac9dce0700ac9e8e0700ac9f2e0700ac9fce0700aca04e0700b0a0ce0700b4a12e0700b8a1ae0700bca1ee0700c0a24e0700c4a28e0700cca2ce0700d0a30e0700d8a34e0700e0a36e0700e8a38e0700f0a3ae0700f8a3ce070100a3ce07010ca3ce070114a3ce070120a3ce07012ca3ae070134a38e070140a36e070150a32e07015ca2ee07016ca2ae07017ca26e070188a20e070198a1ce0701aca18e0701bca14e0701cca10e0701e0a0ee0701f4a0ae070208a06e070218a02e070230a00e0702449fce0702589fae07026c9f6e0702849f2e0702989f0e0702b09ece0702c89e8e0702e09e2e0703009dae0703209cce070354800000000000000000000000184a4165a785a49b16c2605bc971702585c6e0702589cae0702589cce0702589d0e07025c9d2e07025c9d4e0702649d6e0702689d8e0702709dae0702789dae0702809dce0702889dce0702949dae0702a09dae0702b09d8e0702c09d6e0702d09d4e0702e09d0e0702f89cce0703109c8e07032c9c4e0703548020cf0184b98614e1186381c0dd286b81c0da287381c0d7287b81c0d4287b81c0d1288381c0ce288381c0cb288b81c0c9288b81c0c6288b81c0c3288b81c0c1288b81c0be288b81c0bc288381c0b9288381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish (Segment.join b16c0 b16c128 (by decide) (by decide)) (by decide)

def b17 : Box := ⟨56,60,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 128 13906 :=
  Segment.checked (readColumns 128 0x86381c0b7285b81c0b5285381c0b3284b81c0b2284381c0b0283b81c0ae283381c0ad282b81c0ab282381c0aa281381c0a9280381c0a727fb81c0a627eb81c0a527db81c0a527cb81c0a427bb81c0a427ab81c0a3279381c0a3278381c0a3277381c0a2275b81c0a2274b81c0a2273381c0a3272381c0a327028c5bca416d2905aca5168a98596a71612a4570ad17a381c0d927f381c0d6283381c0d3286b81c0d128a381c0cf28cb81c0cd28f381c0cc291b81c0ca294381c0c9296381c0c8298381c0c729a381c0c729bb81c0c729d381c0c729eb81c0c72a0381c0c72a1b81c0c72a2b81c0c82a4381c0c92a5381c0c92a6381c0ca2a6b81c0cb2a7b81c0cd2a8381c0ce2a8b81c0d02a9381c0d12a9b81c0d32a9b81c0d52a9b81c0d72a9b81c0d92a9b81c0db2a9381c0dd2a93806a2e41a7ba069ced1a63c8692f81a33f46850419ec3066d16100000000078381c0d327c381c0cc27fb81c0c8282381c0c6284b81c0c3287381c0c1289381c0c028bb81c0be28db81c0bd290381c0bb292b81c0ba294b81c0b9297381c0b7299b81c0b629c381c0b529eb81c0b32a1381c0b22a3b81c0b12a6381c0af2a8b81c0ae2aab81c0ac2ad381c0aa2af381c0a92b1381c0a72b3381c0a52b5381c0a42b6b81c0a32b8381c0a22b9b81c0a12bb381c0a02bcb81c0a02be381c0a02bf381c0a02c0b81c0a02c1b81c0a02c2b81c0a12c4381c0a22c5381c0a32c6381c0a52c6b81c0a72c7b81c0a92c8381c0ac2c9381c0ae2c9b81c0b22ca381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c128 : Segment b17 128 256 13161 :=
  Segment.checked (readColumns 128 0x20ee0700aca04e0700a89fae0702150a2937bb81c084420a0ddee0702c96484420a11c6e06c8a09c8e07009c9d8e07009c9e4e07009c9eee0700a09f8e0700a0a02e0700a0a0ae0700a4a12e0700a8a18e0700aca1ee0700b0a24e0700b4a2ae0700b8a2ee0700c0a32e0700c4a34e0700cca38e0700d4a3ae0700dca3ce0700e4a3ee0700eca3ee0700f4a3ee070100a3ee070108a3ee070114a3ee070120a3ce07012ca3ae070138a36e070144a34e070154a30e070160a2ce070170a28e070180a24e070190a22e0701a0a1ee0701b0a1ae0701c4a16e0701d4a14e0701e8a10e0701fca0ce070210a0ae070224a06e070238a04e07024ca00e0702649fee0702789fae0702909f8e0702a89f4e0702c09eee0702dc9eae0702f89e0e07031c9d0e07035080000000000000000000000180a1164a6c5a29716ba545b89417024c5c6e0702489cae0702489cce0702489d0e07024c9d4e07024c9d6e0702509d8e0702589dae07025c9dce0702649dee07026c9dee0702789dee0702809dee07028c9dee0702989dee0702a89dce0702b89dae0702c89d8e0702dc9d4e0702f09d0e07030c9cce0703289c6e070350a0af91843bc612e7185b8c618e0186381c0dc286b81c0d9287381c0d7287381c0d4287381c0d1287b81c0ce287b81c0cc287b81c0c9287b81c0c7287b81c0c4287381c0c2287381c0c0287381c0bd286b81c0bb286b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish (Segment.join b17c0 b17c128 (by decide) (by decide)) (by decide)

def b18 : Box := ⟨60,64,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c0 : Segment b18 0 128 13955 :=
  Segment.checked (readColumns 128 0x218e0702e0a16e0702d8a14e0702d0a12e0702c8a10e0702c0a0ee0702b8a0ce0702b4a0ae0702aca08e0702a8a04e0702a4a02e07029c9fee0702989fae0702949f8e0702909f4e0702909eee07028c9eae07028c9e6e0702889e2e0702889dce0702889d8e0702889d2e0702889cee0702889c8e0702889c4e0702889bea316e28c5b0a4169a9459aa616329c57aa9177381c0db27d381c0d7281b81c0d4285b81c0d2288b81c0d028bb81c0ce28eb81c0cc291381c0cb293381c0c9295b81c0c8297b81c0c7299b81c0c729b381c0c629d381c0c629eb81c0c62a0381c0c62a1381c0c62a2b81c0c72a3b81c0c82a5381c0c82a6381c0c92a6b81c0ca2a7b81c0cb2a8b81c0cd2a9381c0ce2a9b81c0d02aa381c0d12aa381c0d32aa381c0d52aab81c0d72aa381c0d92aa381c0db2aa381c0de2a9b806a4e51a83a469cee1a63cc694f91a3bf86870519f43466d1710000000075381c0d727ab81c0ce27e381c0ca281381c0c6283b81c0c4285b81c0c2288381c0c028a381c0bf28cb81c0bd28eb81c0bc291381c0bb293b81c0b9295b81c0b8298381c0b729ab81c0b529d381c0b429fb81c0b32a2381c0b12a4b81c0b02a7381c0ae2a9b81c0ad2abb81c0ab2ae381c0a92b0381c0a82b2381c0a62b4381c0a42b5b81c0a32b7381c0a22b9381c0a12bab81c0a12bbb81c0a02bd381c0a02beb81c0a02bfb81c0a02c1381c0a02c2381c0a12c3381c0a22c4381c0a32c5381c0a42c6381c0a62c7381c0a82c8381c0aa2c8b81c0ad2c9381c0b02ca381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b18c128 : Segment b18 128 256 13121 :=
  Segment.checked (readColumns 128 0x84b81c02b282381c02a27fb81c085428a8df2e0702150a29379381c0b2592110828474b81c0db6db55aac964ac96484420a1dbe28174381c027277b81c02727ab81c02827d381c02827fb81c028281b81c029283b81c029285b81c02a287381c02b288b81c02c289b81c02e28b381c02f28c381c03128d381c03228db81c03428eb81c03628f381c03828fb81c03a28fb81c03c28fb81c03f290381c04128fb81c04428fb81c04628f381c04928f381c04c28e381c05028db81c05328cb81c05628bb81c05a28ab81c05e289b81c062288b81c066288381c06a287381c06f286381c073285381c078284b81c07d283b81c082282b81c087282381c08c281381c091280b81c09627fb81c09c27f381c0a127e381c0a727d381c0ad27c381c0b427b381c0bb279381c0c3276381c0ce200000000000000000000000060a885949c168a645ae9716ea545c094171b81c094272b81c094273b81c094274381c094275381c095275b81c096276381c098276b81c099277381c09b277381c09e277b81c0a0277b81c0a3277b81c0a6277b81c0a9277381c0ad276b81c0b1276381c0b5275b81c0ba274b81c0c0273b81c0c7272381c0d020833cc610ea184b90614e0185b81c0dd286381c0da286b81c0d7286b81c0d5287381c0d2287381c0cf287381c0cd287381c0ca287381c0c8287381c0c5287381c0c3287381c0c0286b81c0be286b81c0bc286381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b18_ok : Covered b18 := finish (Segment.join b18c0 b18c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,64,224,256,77824,98304⟩ := (cutF 88064 (cutA 56 (cutB 240 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutB 240 (cutF 82944 b4_ok b5_ok) (cutF 82944 b6_ok b7_ok))) (cutA 56 (cutB 240 (cutF 93184 b8_ok (cutA 52 b9_ok b10_ok)) (cutF 93184 b11_ok (cutA 52 b12_ok b13_ok))) (cutB 240 (cutF 93184 b14_ok b15_ok) (cutF 93184 b16_ok (cutA 60 b17_ok b18_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
