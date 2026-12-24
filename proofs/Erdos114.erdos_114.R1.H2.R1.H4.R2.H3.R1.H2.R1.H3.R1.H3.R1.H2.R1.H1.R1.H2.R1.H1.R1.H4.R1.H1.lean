import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
def b0 : Box := ⟨64,72,256,276,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14058 :=
  Segment.checked (readColumns 128 0x220e0702d4a20e0702c8a20e0702c0a1ee0702b8a1ee0702b0a1ce0702a8a1ae07029ca18e070298a16e070290a14e070288a12e070284a0ee07027ca0ce070278a08e070274a04e070270a00e07026c9fee0702689fae0702649f4e0702609f0e07025c9ece07025c9e6e0702589e0e0702589dae0702589d4e0702589cee0702589c8e0702589c09716ea5c5ae97167a6058e9815fa645e0e0703716a9d37db81c0d9282381c0d6285b81c0d3288b81c0d028bb81c0cd28e381c0cb290b81c0c9293381c0c7295381c0c5297381c0c3298b81c0c229ab81c0c129c381c0c129e381c0c129f381c0c02a0b81c0c12a2381c0c12a3381c0c22a4b81c0c22a5b81c0c32a6b81c0c42a7381c0c62a8381c0c72a8b81c0c82a9b81c0ca2a9b81c0cc2aa381c0ce2aab81c0d02aab81c0d22aab81c0d42aab81c0d62aa381c0d82aa381c0db2a9b81c0dd2a93806a2e31a7b9c69aec1a5bc4692f71a2bf46850319ec2c66d14100000075b81c0d6279b81c0cf27c381c0cb27eb81c0c8280b81c0c6282381c0c5284381c0c3286381c0c2287b81c0c1289b81c0c028bb81c0bf28db81c0be290381c0be292381c0bd294b81c0bc297381c0bb299b81c0ba29cb81c0b929f381c0b82a1b81c0b62a4b81c0b52a7381c0b32a9381c0b22abb81c0b02adb81c0ae2afb81c0ad2b1b81c0ac2b3381c0aa2b4b81c0a92b6381c0a82b7b81c0a82b8b81c0a72ba381c0a72bb381c0a72bcb81c0a72bdb81c0a72beb81c0a82c0381c0a92c0b81c0aa2c1b81c0ac2c2b81c0ae2c3b81c0b02c4381c0b22c5381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12815 :=
  Segment.checked (readColumns 128 0x210e0700d4a08e0700d09fee070229143337d381c089448c8de8e0702d56a89448c51dae07032d96b55aa25123156b8c05c030174381c02f277b81c02f27a381c02f27cb81c03027f381c030281381c031283381c031285381c032286b81c033288b81c03428a381c03528bb81c03628d381c03828e381c03928f381c03b290381c03d290b81c03f291b81c041292381c043292b81c045293381c048293381c04a293381c04d293381c04f293381c052292b81c056291b81c059290381c05c28eb81c06028db81c06428c381c06828ab81c06c289381c070287b81c074286381c079285381c07d283b81c082282b81c087281381c08c280381c09127f381c09627e381c09b27cb81c0a127bb81c0a627ab81c0ac279b81c0b2278b81c0b9277381c0c129b495d4e070328e751b71381c0da39dc506731119c43866f0c19ac286690819941c661061974186590519541464f06192c1c6430818f4286310e1000000000000632b859ea816b2945b8a417028c5c0a2171b81c0a2272381c0a3272b81c0a3273381c0a4273381c0a6273b81c0a8274381c0aa274381c0ac274381c0af274381c0b2274381c0b5274381c0b9273b81c0bd273381c0c2272b81c0c7271b81c0ce270360401fef0181b9860ce0184381c0dd284b81c0da285b81c0d7286381c0d4286b81c0d1287381c0ce287381c0cb287b81c0c8288381c0c5288381c0c2288381c0bf288381c0bd288b81c0ba288b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨64,72,256,276,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13940 :=
  Segment.checked (readColumns 128 0x21ae0702e0a18e0702d4a18e0702cca16e0702c4a16e0702bca14e0702b4a14e0702a8a12e0702a4a10e07029ca0ce070294a0ae070290a08e070288a04e070284a02e0702809fee07027c9fae0702789f6e0702749f2e0702709eee07026c9eae0702689e6e0702689e0e0702689dae0702689d6e0702689d0e0702689cae0702689c4e0702689bc9a16d26c5a89b1662705889c15e2785e2e0703715ca537e381c0d9282381c0d6286381c0d3289381c0d028c381c0ce28eb81c0cc291381c0ca293b81c0c8295b81c0c6297b81c0c5299b81c0c429b381c0c329d381c0c229eb81c0c22a0381c0c22a1b81c0c22a2b81c0c32a4381c0c32a5381c0c42a6381c0c52a7381c0c62a8381c0c72a9381c0c82a9b81c0ca2aa381c0cb2aab81c0cd2ab381c0cf2ab381c0d12ab381c0d32abb81c0d52ab381c0d72ab381c0d92aab81c0db2aab81c0de2aa3806a4e41a8ba469eee1a6bcc694f81a3bf86870519fc3067116100000075b81c0d5279b81c0ce27cb81c0ca27f381c0c7281381c0c5283381c0c3284b81c0c2286b81c0c1288b81c0bf28ab81c0bf28c381c0be28eb81c0bd290b81c0bc293381c0bb295381c0ba297b81c0b929ab81c0b829d381c0b72a0381c0b62a2b81c0b52a5b81c0b42a8381c0b32aa381c0b12acb81c0b02aeb81c0ae2b0b81c0ad2b2b81c0ac2b4381c0ab2b5b81c0aa2b7381c0a92b8b81c0a92ba381c0a82bb381c0a82bcb81c0a82bdb81c0a82bf381c0a82c0381c0a92c1381c0aa2c2381c0ab2c3381c0ac2c3b81c0ae2c4b81c0b02c5b81c0b22c6381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12597 :=
  Segment.checked (readColumns 128 0x83b81c033282381c03227fb81c089448c4df4e070221103037a381c0b45a221102f476b81c0d56ab2994b45a21d0e2e66b0b85c02d174381c02d277381c02d27a381c02d27cb81c02d27eb81c02e281381c02e283381c02f284b81c02f286b81c030288381c03128a381c03228bb81c03428cb81c03528db81c03728eb81c03928fb81c03a290381c03c290b81c03e291381c041291b81c043292381c045292381c048292381c04b292381c04d291b81c050291381c054290381c05728eb81c05b28db81c05e28c381c06228b381c066289b81c06a288381c06e287381c073286381c077284b81c07c283b81c081282b81c085281381c08a280381c08f27f381c09527e381c09a27d381c0a027c381c0a527b381c0ab27a381c0b1279381c0b8277b81c0c0275b81c0ca29b485c4e070368e711919bc5866d1319a4446670f198c386610c19742c6590b19542c64f0b192c306450d18f43c62f1410000000000000632b059ea716b2905b6a21702845c0a1171381c0a1271b81c0a1272381c0a2272b81c0a3273381c0a5273b81c0a7273b81c0a9274381c0ab274381c0ae274381c0b1274381c0b4273b81c0b8273b81c0bc273381c0c1272b81c0c7271b81c0ce2703604001f8ec180390606e0182b81c0dd283381c0da283b81c0d7284381c0d4284b81c0d1285381c0ce285b81c0cb285b81c0c8286381c0c5286381c0c2286b81c0bf286b81c0bd286b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨64,72,276,296,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13503 :=
  Segment.checked (readColumns 128 0x83381c0bd283381c0bb283381c0b8283381c0b6283381c0b3283381c0b1282b81c0af282b81c0ad282381c0ab281b81c0a9281381c0a8280b81c0a627fb81c0a527f381c0a327eb81c0a227db81c0a127cb81c0a027c381c09f27b381c09e27a381c09d279381c09c278381c09c276b81c09b275b81c09b274b81c09a273381c09a271b81c09a26fa6c5b69b16a26c5969c1612705729e178381c0dc27db81c0d9281b81c0d6285b81c0d3288b81c0d028bb81c0cd28e381c0ca290b81c0c8293381c0c6295381c0c4297381c0c2299381c0c029b381c0bf29d381c0be29eb81c0be2a0381c0bd2a1b81c0bd2a3381c0bd2a4381c0be2a5b81c0be2a6b81c0bf2a7b81c0c02a8b81c0c12a9b81c0c22aa381c0c42ab381c0c52abb81c0c72ac381c0c92ac381c0cb2acb81c0cd2acb81c0cf2acb81c0d22acb81c0d42acb81c0d62ac381c0d92abb81c0db2ab381c0dd2aab806a8e51a93a46a0ee1a73d0696fa1a3c046870819f4446691e1000074381c0d6277b81c0cf279b81c0cb27bb81c0c827db81c0c527f381c0c4280b81c0c2282381c0c1283b81c0c0285381c0c0286b81c0bf288381c0bf289b81c0be28b381c0be28d381c0be28eb81c0bd291381c0bd293381c0bd296381c0bc299b81c0bc29d381c0bb2a0b81c0ba2a4381c0b92a6b81c0b82a9b81c0b72ac381c0b62ae381c0b62afb81c0b52b1b81c0b42b3381c0b32b5381c0b22b6b81c0b12b7b81c0b12b9381c0b02bab81c0b02bbb81c0b02bd381c0b02be381c0b02bf381c0b02c0381c0b12c1381c0b22c2381c0b42c3381c0b62c3b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12520 :=
  Segment.checked (readColumns 128 0x82b81c037281381c03627f381c08b458d4df2e0702291434379b81c0b55aa291433476381c0d66b32d96b55aa25123266b0c85c031174381c031277381c031279b81c03127c381c03127e381c031280381c032282381c032283b81c033285b81c033287381c034288b81c03528a381c03728b381c03828cb81c03928e381c03b28f381c03d290381c03e290b81c041291381c043291b81c045292381c047292381c04a292381c04d292381c04f292381c052291381c056290381c05928f381c05c28e381c06028cb81c06428bb81c06828a381c06c288b81c070287381c075286381c079284b81c07e283381c083282381c087281381c08c27fb81c09227eb81c09727db81c09c27c381c0a227b381c0a827a381c0ad279381c0b4277b81c0bb276381c0c2299cc1d2e07032ce792071381c0db39f46067b1319ec3c6790b19e41c6770419d404672ff19bbf466cfb19abe8666f91993e0660f8197bdc65af7195bdc652f7193bdc64af8191be0640f918f3e8636fb18c3f062afe187c0440000196b316aab85b6ac1702ac5c0ab1702ac5c4e0702b09c4e0702b49c6e0702bc9c6e0702c49c8e0702cc9c8e0702d49cae0702e09cae0702f09cae0703009c8e0703109c8e0703249c6e0703409c0d9100000007a38c5f0e017db81c0db27eb81c0d827fb81c0d5280381c0d2280b81c0cf281b81c0cc282381c0c9282381c0c6282b81c0c3283381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨64,72,256,276,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13806 :=
  Segment.checked (readColumns 128 0x210e0702eca10e0702e4a10e0702d8a0ee0702d0a0ee0702c8a0ce0702c0a0ce0702b8a0ae0702b0a08e0702a8a06e0702a4a04e07029ca00e0702989fee0702909fae07028c9f6e0702889f4e0702849f0e0702809ece07027c9e8e07027c9e4e0702789dee0702789dae0702749d4e0702749d0e0702749cae0702749c4e0702789be9e16da785ac9f16828058ea116028856ea4178b81c0dc27e381c0d8282b81c0d5286381c0d3289b81c0d128cb81c0ce28f381c0cc291b81c0ca294381c0c9296381c0c7298381c0c629a381c0c529c381c0c429db81c0c429f381c0c42a0b81c0c32a2381c0c42a3b81c0c42a4b81c0c42a6381c0c52a7381c0c62a8381c0c72a9381c0c82a9b81c0c92aab81c0ca2ab381c0cc2abb81c0ce2abb81c0d02ac381c0d22ac381c0d42ac381c0d62ac381c0d82ac381c0da2abb81c0dc2ab381c0de2aab846a8e61a9ba86a2ef1a73d0698fa1a4c0068b061a043867517100000076381c0d527a381c0ce27d381c0c927fb81c0c6281b81c0c4283b81c0c2285b81c0c0287381c0bf289381c0be28b381c0bd28d381c0bc28f381c0bb291b81c0ba293b81c0b9296381c0b8298b81c0b829b381c0b729e381c0b62a0b81c0b52a3b81c0b42a6381c0b32a8b81c0b22ab381c0b12adb81c0af2afb81c0ae2b1b81c0ad2b3b81c0ac2b5381c0ab2b6b81c0ab2b8381c0aa2b9b81c0a92bb381c0a92bc381c0a92bdb81c0a92beb81c0a92c0381c0a92c1381c0aa2c2381c0aa2c3381c0ab2c4381c0ad2c5381c0ae2c5b81c0b02c6b81c0b32c7381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12374 :=
  Segment.checked (readColumns 128 0x20ee0700c0a06e0700bc9fee07021d0e2e37d381c087438b4de8e0702cd6686430b11dae070355aaca652cd6686430b19ac2b1700ac5d0e0700ac9dce0700ac9e8e0700ac9f2e0700ac9fae0700aca02e0700b0a0ae0700b0a12e0700b4a18e0700b8a20e0700bca26e0700c0a2ce0700c4a30e0700cca34e0700d4a38e0700d8a3ae0700e0a3ee0700e8a40e0700f0a42e0700f8a42e070104a44e07010ca44e070118a44e070124a42e07012ca42e070138a3ee070148a3ae070154a36e070164a32e070170a2ce070180a28e070190a24e0701a0a20e0701b4a1ae0701c4a16e0701d8a12e0701e8a0ee0701fca0ae070210a06e070224a02e0702389fee07024c9fae0702649f6e0702789f2e0702909f0e0702a89eae0702c49e6e0702e09e0e0702fc9d8e0703249c4e070368a691f199c706651a198c5c65f1519745065913195448651111934446471219044c635171000000000000000632a859ea516aa885b6a116fa805c0a0171381c0a0271b81c0a0272381c0a1272b81c0a2273381c0a4273381c0a5273b81c0a8273b81c0aa274381c0ad274381c0b0274381c0b4273b81c0b7273b81c0bc273381c0c1272b81c0c6271b81c0ce27036040001f0ea17eb905fee0180b81c0dd281b81c0da282381c0d7282b81c0d4283381c0d1283381c0ce283b81c0cb284381c0c8284381c0c5284381c0c3284381c0c0284381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨64,68,256,276,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14240 :=
  Segment.checked (readColumns 128 0x83381c0bd283381c0ba282b81c0b8282b81c0b6282381c0b4282381c0b2281b81c0b0281381c0ae280b81c0ad280381c0ab27fb81c0aa27eb81c0a827e381c0a727d381c0a627cb81c0a527bb81c0a327b381c0a227a381c0a2279381c0a1278381c0a0277381c0a0275b81c09f274b81c09f273381c09f272381c09f27027c5be9f16da7c5ae9f169a80598a1162a845cce07037978a337bb81c0d8280b81c0d5284b81c0d2288381c0cf28b381c0cd28e381c0cb290b81c0c9293381c0c7295b81c0c6297b81c0c5299b81c0c429bb81c0c329d381c0c229f381c0c22a0b81c0c22a2381c0c22a3b81c0c22a4b81c0c32a6381c0c32a7381c0c42a8381c0c52a9381c0c62aa381c0c72aab81c0c92abb81c0ca2ac381c0cc2acb81c0ce2acb81c0d02ad381c0d12ad381c0d32ad381c0d62ad381c0d82ad381c0da2acb81c0dc2ac3806aee31ab39c6a8eb1a9bc06a0f51a73e8697001a3c1c6870e19e45c65d2810000078b81c0cf27cb81c0c927f381c0c5281b81c0c2283b81c0c0285b81c0be287b81c0bc289b81c0bb28bb81c0ba28db81c0b928fb81c0b8292381c0b7294381c0b6296b81c0b5299381c0b529bb81c0b429eb81c0b32a1381c0b22a4381c0b12a6b81c0b02a9381c0af2abb81c0ae2adb81c0ad2b0381c0ac2b2381c0ab2b4381c0aa2b5b81c0a92b7381c0a82b8b81c0a72ba381c0a72bbb81c0a62bd381c0a62be381c0a62bfb81c0a52c0b81c0a62c2381c0a62c3381c0a72c4381c0a82c5381c0a92c6381c0aa2c6b81c0ac2c7b81c0ae2c8381c0b12c9381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12958 :=
  Segment.checked (readColumns 128 0x84b81c02d282b81c02c280381c086430acdf6e0702150a2a37ab81c0b359a150a29476b81c0ca652cd6685428a55b228172b81c028276381c028279381c02827bb81c02827e381c028280381c029282381c029284381c02a286381c02b287b81c02b289b81c02c28b381c02e28cb81c02f28db81c03028eb81c03228f381c034290381c036290b81c038291381c03a291b81c03c291b81c03f291b81c041291b81c044291b81c046291b81c049291381c04c290381c05028f381c05328e381c05728d381c05a28c381c05e28b381c06228a381c066289381c06a288381c06f287381c073286381c078285381c07d284381c082283381c087282381c08c281381c092280381c09727fb81c09d27eb81c0a327db81c0a927cb81c0af27b381c0b6279b81c0be277b81c0c829a48dc8e070364e6d1c19ac6466917199c5466513198c4865f111974406590f19543c6510f192c406471019044863515100000000000062a9859ca116a27c5b49d16f2705c09c171381c09c272381c09c272b81c09d273381c09e273381c09f273b81c0a1274381c0a3274381c0a5274b81c0a8274b81c0ab274b81c0ae274b81c0b2274b81c0b6274381c0ba274381c0bf273b81c0c5272b81c0cd271381c0d82007b3c85f8e917fb90600e1181381c0de281b81c0db282381c0d9282381c0d6282b81c0d3283381c0d1283381c0ce283381c0cb283381c0c9283b81c0c6283b81c0c4283b81c0c1283381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨68,72,256,276,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14253 :=
  Segment.checked (readColumns 128 0x20ae0702f4a0ae0702eca0ae0702e4a08e0702dca08e0702d4a06e0702cca04e0702c4a04e0702bca02e0702b49fee0702b09fce0702a89fae0702a49f8e07029c9f4e0702989f2e0702949eee0702909ece07028c9e8e0702889e4e0702849e0e0702809dce07027c9d8e07027c9d4e07027c9cee0702789cae0702789c4e0702789be9e16e27c5b29f16a27c59ea0164280580a1179381c0da59a9cdfae070358a0ce07034ca1ae070340a28e070338a34e070330a3ee070328a48e070320a52e070318a5ce070314a64e070310a6ce07030ca72e070308a7ae070308a80e070304a86e070304a8ce070308a92e070308a96e07030ca9ce07030caa0e070310aa4e070314aa8e070318aace070320aaee070324ab0e070328ab2e070330ab4e070338ab6e070340ab6e070348ab6e070350ab6e070358ab6e070360ab6e07036cab4e070374ab2e01ac38c6aee81aabb06a6f11a8bd869efc1a5c04691081a1c3c6791810000076b81c0d327b381c0cb27e381c0c6280b81c0c3282b81c0c0284b81c0be286b81c0bd288b81c0bb28ab81c0ba28cb81c0b928eb81c0b8290b81c0b7292b81c0b6295381c0b5297b81c0b529a381c0b429cb81c0b329fb81c0b22a2381c0b22a5381c0b12a7b81c0b02aa381c0af2acb81c0ae2aeb81c0ac2b0b81c0ab2b2b81c0aa2b4b81c0a92b6381c0a92b7b81c0a82b9381c0a72bab81c0a72bc381c0a62bdb81c0a62beb81c0a62c0381c0a62c1381c0a62c2381c0a62c3b81c0a72c4b81c0a82c5381c0aa2c6381c0ab2c7381c0ad2c7b81c0b02c8b81c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12973 :=
  Segment.checked (readColumns 128 0x85381c02e283b81c02d281381c086430b0dfae0702190c2b37c381c0b359a150a2a478b81c0ca652cd6685428a55cee070379ae293700a05d2e0700a09dee0700a09eae0700a09f2e0700a09fce0700a4a04e0700a4a0ce0700a8a14e0700a8a1ae0700aca22e0700b0a28e0700b4a2ee0700b8a34e0700c0a38e0700c4a3ce0700cca3ee0700d4a42e0700dca44e0700e4a44e0700eca46e0700f4a46e070100a48e070108a46e070114a46e070120a44e07012ca42e070138a3ee070144a3ae070154a36e070164a32e070170a2ee070180a2ae070190a26e0701a0a22e0701b4a1ee0701c4a1ae0701d8a16e0701eca12e070200a0ee070214a0ae070228a06e07023ca02e0702549fee0702689fce0702809f8e0702989f4e0702b09eee0702cc9eae0702ec9e2e070310a652875381c0d039b47466d1a19ac5c66915199c4c6651119844065f0f196c386570e194c3864f0e192c386450f18fc406371310000000000006329c59ca316aa805b49f16fa785c09e171381c09e272381c09e272b81c09f273381c0a0273381c0a1273b81c0a3274381c0a5274381c0a8274b81c0aa274b81c0ae274b81c0b1274b81c0b5274381c0b9274381c0be273b81c0c3273381c0ca272381c0d320007d3b05fae617fb88600e0180b81c0dc281381c0da281b81c0d7282381c0d4282381c0d2282b81c0cf282b81c0cc282b81c0ca283381c0c7283381c0c5283381c0c2283381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨64,72,276,296,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14019 :=
  Segment.checked (readColumns 128 0x202e070304a02e0702f8a02e0702f0a02e0702e4a02e0702dca02e0702d4a02e0702c8a00e0702c0a00e0702b89fee0702b09fce0702ac9fae0702a49f8e0702a09f4e0702989f2e0702949f0e0702909ece0702889e8e0702849e6e0702809e2e07027c9dee0702789dae0702789d6e0702749d0e0702709cce0702709c6e0702709c09c16e2705b09c1692705949d1612745749f178b81c0dc55a98dfae070360a0ce070354a1ae070348a28e07033ca32e070334a3ee070328a48e070320a52e070318a5ae070310a62e070308a6ae070304a72e0702fca7ae0702fca80e0702f8a86e0702f8a8ce0702f8a92e0702f8a98e0702f8a9ce0702fcaa0e0702fcaa4e070300aa8e070308aace07030cab0e070310ab2e070318ab4e070320ab6e070328ab8e070330ab8e070338abae070340abae070348abae070354ab8e07035cab8e070364ab6e070370ab4e070378ab2e21ac3986aeea1aabbc6a6f41a83e869aff1a541868d0d1a0c546731f100075381c0d4279381c0cc27bb81c0c727e381c0c3280381c0c0281b81c0be283b81c0bc285381c0bb287381c0ba288b81c0b928ab81c0b828c381c0b828e381c0b7290381c0b7292381c0b7294381c0b7296b81c0b7299b81c0b629d381c0b62a0381c0b62a3381c0b52a6381c0b52a9381c0b42abb81c0b32adb81c0b32b0381c0b22b1b81c0b22b3b81c0b12b5381c0b12b6b81c0b02b8381c0b02b9b81c0af2bab81c0af2bc381c0ae2bdb81c0ae2beb81c0ae2bfb81c0af2c1381c0af2c2381c0b02c3381c0b12c3b81c0b22c4b81c0b32c5b81c0b52c6381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13057 :=
  Segment.checked (readColumns 128 0x20ce0700c8a04e070225123137f381c088440c0df2e070221102f37a381c0b45a21d0e2e476381c0d56ab2994b45a21d0e2d66b0b45c02c173b81c02c276b81c02c279b81c02c27bb81c02c27e381c02c280381c02d282381c02d283b81c02e285b81c02f287381c030288b81c03128a381c03228bb81c03328d381c03528e381c03628fb81c038290b81c03a291b81c03c292381c03e292b81c040292b81c043293381c045293381c048293381c04b293381c04d292b81c051291b81c054290b81c05728f381c05b28e381c05f28cb81c06328bb81c06728a381c06b288b81c06f287b81c074286381c078285381c07d283b81c082282b81c087281b81c08c280381c09227f381c09727e381c09d27d381c0a327c381c0a927ab81c0af279b81c0b629e4b1dee0702fce812375b81c0c93a1469c4e070368e87131a143c6830c1a0c246810619fc0c67d0119ebfc678fe19d3f0672fb19bbe866cf919a3e4666f8198be065ef81973e0658f81953e0650f81933e4646f9190be863efb18e3f0630fd18a3fc61905100612cc59cac16b2a45b6a816fa9c5c0a71702a05c4e0702a49c4e0702a89c6e0702b09c6e0702b89c8e0702c09c8e0702cc9cae0702d89cae0702e89cae0702f89cae0703089c8e0703209c6e07033c9c0d8100000000773a05e8e117bb81c0dd27cb81c0da27db81c0d627e381c0d327eb81c0d027f381c0cd27fb81c0ca280381c0c7280b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨64,72,276,296,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13855 :=
  Segment.checked (readColumns 128 0x7e381c0c627e381c0c327e381c0c027e381c0be27e381c0bb27e381c0b927e381c0b627e381c0b427db81c0b227d381c0b027d381c0af27cb81c0ad27c381c0ac27b381c0aa27ab81c0a927a381c0a8279381c0a6278b81c0a5277b81c0a4276b81c0a3275b81c0a2274b81c0a2273b81c0a1272b81c0a0271b81c0a02702805baa016ca805a8a1166a8458aa215ea8c56aa5179381c0dc27eb81c0d8283381c0d5287381c0d228a381c0d028d381c0cd290381c0cb292b81c0c9295381c0c7297381c0c5299b81c0c329bb81c0c229d381c0c129f381c0c02a0b81c0c02a2381c0bf2a3b81c0bf2a5381c0bf2a6b81c0c02a7b81c0c02a9381c0c12aa381c0c22ab381c0c32ac381c0c42acb81c0c52adb81c0c72ae381c0c92aeb81c0cb2aeb81c0cd2af381c0cf2af381c0d12af381c0d32af381c0d62af381c0d82aeb81c0da2aeb81c0dd2ae3806b6e31ad3a06b0ec1ab3c46a8f61a93ec69f011a5c1c68f0e1a145c67322100075b81c0d3279b81c0cb27c381c0c627eb81c0c2280b81c0bf282b81c0bd284381c0bb286381c0b9287b81c0b8289b81c0b728b381c0b628d381c0b628f381c0b5290b81c0b5292b81c0b5295381c0b5297b81c0b529ab81c0b429db81c0b42a1381c0b42a4381c0b42a7381c0b32aa381c0b32acb81c0b22aeb81c0b22b1381c0b12b2b81c0b12b4b81c0b12b6381c0b02b7b81c0b02b9381c0b02bab81c0af2bc381c0af2bd381c0af2beb81c0af2bfb81c0af2c1381c0af2c2381c0b02c3381c0b02c4381c0b12c5381c0b22c6381c0b42c6b81c0b62c7b81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12883 :=
  Segment.checked (readColumns 128 0x20ae0700c0a04e070221102f37f381c087438b8df2e07021d0e2d37a381c0b359a190c2c476381c0d56ab2994b359a190c2b66b0a85c02a173b81c02a276b81c029279381c02927bb81c02a27db81c02a27fb81c02a281b81c02b283b81c02c285381c02c286b81c02d288381c02e289b81c03028b381c03128cb81c03228db81c03428f381c036290381c038290b81c03a291381c03c291b81c03e292381c041292381c043292381c046292381c049291b81c04c291381c04f290381c05228f381c05628e381c05928d381c05d28c381c06128ab81c065289b81c069288b81c06e287381c072286381c077285381c07c283b81c081282b81c086281b81c08b280b81c09027fb81c09627eb81c09c27db81c0a227cb81c0a827b381c0ae27a381c0b6278381c0be29e4a1d8e070320e811e71381c0d93a0c5c681131a044067f0d19f42867d0719ec146790319d4046730019c3fc66efe19abf4668fc1993f0662fb197bec65afa1963e8654fa1943e864cfb1923ec644fb1903f063afd18d3f862d0018840c40188b01672a85aca716da985bea61702985c0a6171381c0a7271381c0a9271b81c0ab271b81c0ad272381c0af272381c0b2272381c0b5272b81c0b9272b81c0bd272b81c0c2272381c0c7271b81c0ce270360400000000001dee1179b81c0dd27ab81c0d927bb81c0d527c381c0d227cb81c0cf27d381c0cc27db81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨64,72,296,316,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13557 :=
  Segment.checked (readColumns 128 0x1f8e0703149fae0703089fce0702fc9fce0702f49fce0702e89fee0702dc9fee0702d49fee0702c89fce0702c09fce0702b89fae0702b09f8e0702ac9f6e0702a49f4e07029c9f2e0702989f0e0702909eee07028c9eae0702889e8e0702849e4e0702809e0e07027c9dce0702789d8e0702749d4e0702709d0e0702709cae07026c9c6e07026c9c09a16da685aa9a1662685869a15da6c5e0e0703715e9f37db81c0d9282381c0d5285b81c0d2289381c0cf28c381c0cc28eb81c0c8291381c0c5293b81c0c2295b81c0c0298381c0bd29a381c0bc29bb81c0ba29db81c0b929f381c0b82a1381c0b72a2b81c0b72a4381c0b72a5381c0b82a6b81c0b82a7b81c0b92a8b81c0ba2aa381c0bb2aab81c0bc2abb81c0be2acb81c0bf2ad381c0c12adb81c0c42ae381c0c62ae381c0c82aeb81c0ca2aeb81c0cc2aeb81c0cf2aeb81c0d12aeb81c0d42aeb81c0d62ae381c0d92adb81c0db2ad381c0de2acb846b0e61ab3a86a8f01a8bd469efb1a64086910a1a1c486791c10073b81c0d5276b81c0ce278b81c0c927ab81c0c527bb81c0c227d381c0c027eb81c0be280381c0bd281381c0bc282b81c0bb284381c0ba285381c0ba286b81c0ba288381c0ba289381c0ba28ab81c0bb28c381c0bb28db81c0bb28fb81c0bc292381c0bc295b81c0bc29a381c0bc29eb81c0bc2a3381c0bb2a6381c0bb2a9381c0bb2abb81c0ba2adb81c0ba2afb81c0b92b1381c0b92b2b81c0b82b4b81c0b82b6381c0b72b7b81c0b62b8b81c0b62ba381c0b52bbb81c0b52bcb81c0b52bdb81c0b52beb81c0b62bfb81c0b62c0b81c0b72c1b81c0b92c2b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13067 :=
  Segment.checked (readColumns 128 0x81b81c03a280381c08d468e4df8e070231183737c381c08b458d8de4e0702d96c8b458d51d8e070359accb65ad56a8a450d19ac341700cc5cee0700cc9dae0700cc9e4e0700c89ece0700c89f4e0700cc9fce0700cca04e0700cca0ae0700d0a12e0700d4a18e0700d4a1ee0700d8a24e0700e0a28e0700e4a2ee0700e8a32e0700f0a38e0700f4a3ce0700fca40e070104a44e07010ca48e070114a4ae07011ca4ee070128a50e070130a50e07013ca50e070148a4ce070154a4ae070160a46e07016ca42e07017ca3ce07018ca36e07019ca30e0701aca2ae0701bca24e0701cca1ee0701dca18e0701f0a12e070204a0ee070218a08e07022ca02e0702409fce0702549f8e07026c9f2e0702809eee0702989e8e0702b09e4e0702cc9dee0702e8a852a76381c0c13a2c85d2e07032ce8f1871381c0da3a44406910b1a3c1868f021a33f468afa1a23d8688f41a1bc4682ef1a03b867eec19f3ac678ea19dba4674e819c39c66ce719ab98666e6198b9865ee6197398658e6194b9c64ee7192ba0644e818fba4638ea18cbac62cec1893b861af21833e84196ba16aad45b8b41702d05c0b41702d85c0b7171381c0ba271381c0bc271381c0bf271b81c0c3271b81c0c7271b81c0cb271b81c0d12703684000000000001d4e2178381c0dc27a381c0d727b381c0d327c381c0cf27d381c0cc27db81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨64,72,316,336,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13406 :=
  Segment.checked (readColumns 128 0x1d2e0703589dae0703409e0e0703309e4e0703209e6e0703109e8e0703049eae0702f49ece0702ec9ece0702e09ece0702d89ece0702cc9ece0702c49ece0702bc9eae0702b49e8e0702ac9e6e0702a89e4e0702a09e2e07029c9e0e0702949dee0702909dae07028c9d8e0702849d4e0702809d0e07027c9cce0702789c8e0702789c09d16f2705b49c16a26c5969b161a685769a178381c0dc58a74df6e070364a08e070354a18e070344a24e070338a30e070328a3ce07031ca46e07030ca50e0702fca58e0702f0a62e0702e4a6ae0702dca72e0702d4a78e0702cca80e0702c8a86e0702c8a8ce0702c8a92e0702c8a98e0702c8a9ee0702c8aa2e0702ccaa6e0702d0aace0702d4ab0e0702dcab2e0702e0ab6e0702e8ab8e0702f0abce0702f8abee070304ac0e07030cac0e070314ac2e070320ac2e070328ac2e070334ac2e07033cac2e070348ac2e070350ac0e07035cac0e070368abee070370abce01ae38c6b6e81acbb46aef21aabe06a4ff1a7c186990e1a3c5468320173381c0d5276381c0cd277b81c0c7279381c0c327ab81c0c027bb81c0bd27d381c0bb27e381c0b927f381c0b7280381c0b6281b81c0b5282b81c0b4283b81c0b4284b81c0b4286381c0b4287381c0b5288381c0b6289381c0b728a381c0b828bb81c0b928d381c0ba28fb81c0ba293381c0bb29a381c0bc2a144622e0702f0e97158ab81c0bd3a8381c0bd2aab81c0bd2acb81c0bd2aeb81c0bd2b0b81c0bd2b2381c0bd2b3b81c0bd2b5381c0bc2b6b81c0bc2b8381c0bb2b9b81c0bb2bab81c0bb2bc381c0bb2bd381c0bb2be381c0bb2bf381c0bc2c0381c0bc2c0b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13479 :=
  Segment.checked (readColumns 128 0x80381c03d27f381c08e470f0df4e0702351a3a37b381c0b75ba351a39478b81c0b65b2311838475b81c0d96a8dcdac361700d85cce0700d49d8e0700d49e0e0700d09eae0700d09f2e0700d09f8e0700d4a00e0700d4a06e0700d8a0ce0700d8a12e0700dca18e0700e0a1ee0700e4a22e0700e8a28e0700eca2ce0700f4a32e0700f8a36e070100a3ae070108a3ee07010ca42e070114a46e070120a48e070128a4ce070130a4ee07013ca50e070148a52e070154a52e070160a4ee07016ca4ae070178a46e070188a40e070198a3ae0701a8a34e0701b8a2ce0701c8a26e0701d8a20e0701eca18e0701fca12e070210a0ce070224a06e070238a00e0702509fae0702649f4e07027c9f0e0702949eae0702aca893279381c0b13a44a9dee0702e4e972376381c0c13a6c71d0e07032ce9d1470368a9f0c1a741869d011a73ec69af71a6bcc698ef1a5bb0694ea1a4ba0690e61a3b9068ce21a2b84688e01a1380682e070378a7ee070374a7ce070374a78e070374a74e070370a72e070370a6ee070370a6ae070370a66e070370a62e070370a5ce070374a58e070374a52e070374a4ee070378a48e070378a42e018f380636e018c38062ae018938861ce4184ba8606f2106730c5aec01703005c0c21703105c4e07031c9c6e0703289c6e0703389c6e07034c9c0da10000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨64,72,296,316,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 14101 :=
  Segment.checked (readColumns 128 0x7b381c0cb27bb81c0c727c381c0c427c381c0c127cb81c0be27d381c0bc27d381c0b927d381c0b627d381c0b427cb81c0b227cb81c0b027c381c0ae27bb81c0ac27b381c0ab27ab81c0a927a381c0a7279b81c0a6279381c0a5278381c0a3277381c0a2276b81c0a1275b81c0a0274b81c09f273b81c09e272b81c09d271381c09d2702705ba9c16c26c5a69b165a6c5869b15e2705e2e070371629f37eb81c0d8283381c0d5287381c0d128a381c0ce28d381c0cb290381c0c8292b81c0c5295381c0c2297381c0c0299b81c0be29bb81c0bc29d381c0ba29f381c0b92a0b81c0b82a2b81c0b82a4381c0b82a5b81c0b82a6b81c0b82a8381c0b82a9381c0b92aab81c0ba2abb81c0bb2acb81c0bd2ad381c0be2ae381c0c02aeb81c0c22af381c0c42afb81c0c62b0381c0c92b0381c0cb2b0b81c0cd2b0b81c0d02b0b81c0d22b0b81c0d52b0381c0d72b0381c0da2afb81c0dc2af3806bae31ae39c6b4ec1ac3c06acf51aa3ec6a3011a741c6970d1a34546811d1074b81c0d3278381c0ca27ab81c0c527cb81c0c127e381c0bd280381c0ba281b81c0b8283381c0b6284b81c0b5286381c0b4287b81c0b3289381c0b228b381c0b228cb81c0b228e381c0b328fb81c0b3291b81c0b4294381c0b4296b81c0b429ab81c0b529eb81c0b52a2b81c0b52a5b81c0b62a8b81c0b62abb81c0b52adb81c0b52afb81c0b62b1b81c0b62b3381c0b52b4b81c0b52b6381c0b52b7b81c0b52b9381c0b52bab81c0b42bbb81c0b42bd381c0b42be381c0b42bfb81c0b42c0b81c0b42c1b81c0b52c2b81c0b62c3b81c0b72c4381c0b82c5381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13596 :=
  Segment.checked (readColumns 128 0x81b81c035280381c08a450ccdf8e070225123237c381c089448c4de6e0702d16888440c11d8e07036db6d56ab2994b45a221102f76b0bc5c02e173b81c02e276b81c02e279381c02d27b381c02d27d381c02e27f381c02e281381c02e282b81c02f284b81c030286381c031287b81c032289381c03328ab81c03428bb81c03528d381c03728e381c03828fb81c03a290b81c03c291b81c03e292b81c040293b81c042294b81c045295381c047295381c04a295b81c04d294b81c050294381c053293381c057292381c05a290b81c05e28f381c06228db81c06628c381c06a28b381c06e289b81c072288381c077286b81c07c285381c080283b81c085282b81c08b281381c09027fb81c09627eb81c09b27d381c0a127c381c0a72a1cc9eae0702b8e8d2a79381c0b63a448ddee0702f8e951c75b81c0c83a5c51c4e070364e970d1a5c24695051a5404692fd1a43e8690f81a3bd468cf31a2bc4686f01a13b8682ed1a03b067ceb19eba8676ea19d3a4670e919bba066ae8199ba0662e8197ba065ae8195ba0652e81933a4646ea1903a863ceb18dbb062eed18a3bc61ef41843ed8ab82682c85aeb016eabc5c0b01702c45c0b21702d05c4e0702dc9c4e0702e89c6e0702f49c6e0703009c6e0703149c8e0703249c6e0703409c0d9100000000000000076381c0dc278381c0d7279381c0d227a381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨64,72,296,316,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13885 :=
  Segment.checked (readColumns 128 0x76b81c0d3277b81c0cf278381c0cb279381c0c7279b81c0c427a381c0c127a381c0be27a381c0bb27a381c0b927a381c0b727a381c0b5279b81c0b2279b81c0b1279381c0af278b81c0ad278381c0ac277b81c0aa276b81c0a9276381c0a8275b81c0a6274b81c0a5273b81c0a4273381c0a3272381c0a2271381c0a226fa845b8a016ca805aaa0167a7c58ea015fa80570a1179381c0dc27f381c0d8283b81c0d5287381c0d228ab81c0cf28db81c0cc290b81c0c9293381c0c6295b81c0c4297b81c0c229a381c0c029c381c0be29e381c0bc29fb81c0bb2a1b81c0ba2a3381c0ba2a4b81c0b92a6381c0b92a7b81c0ba2a8b81c0ba2aa381c0bb2ab381c0bc2ac381c0bd2ad381c0be2ae381c0bf2aeb81c0c12afb81c0c32b0381c0c52b0381c0c72b0b81c0ca2b1381c0cc2b1381c0ce2b1381c0d12b1381c0d32b1381c0d62b1381c0d82b0b81c0db2b0381c0dd2b03806bce41aeba46b8ed1ad3c86b0f71aabf46a7031a7c24699101a3c5c681201074b81c0d3278b81c0ca27b381c0c427d381c0c027f381c0bc280b81c0b9282381c0b7283b81c0b5285b81c0b3287381c0b2288b81c0b128a381c0b128bb81c0b028d381c0b028f381c0b1290b81c0b1292b81c0b1295381c0b2298381c0b229bb81c0b329fb81c0b32a3b81c0b42a7381c0b42a9b81c0b42acb81c0b42af381c0b42b0b81c0b42b2b81c0b52b4381c0b52b5b81c0b52b7b81c0b52b9381c0b52ba381c0b42bbb81c0b42bd381c0b42be381c0b42bfb81c0b42c0b81c0b52c1b81c0b52c2b81c0b52c3b81c0b62c4b81c0b72c5b81c0b92c6381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13494 :=
  Segment.checked (readColumns 128 0x206e0700c8a00e070225123137e381c088440c0df0e0702d16888440bd1e6e0702d16887438b91d8e070361ac2d36a8b05c02c173b81c02b276381c02b278b81c02b27b381c02b27d381c02b27f381c02c280b81c02c282b81c02d284381c02d285b81c02e287381c02f288b81c03028a381c03228b381c03328cb81c03528db81c03628eb81c038290381c03a291381c03c292381c03e292b81c040293b81c043294381c045294381c048294381c04b293b81c04e292b81c051291b81c055290b81c05828f381c05c28e381c06028cb81c06428bb81c06828a381c06c289381c071287b81c075286381c07a285381c07f283b81c084282b81c089281381c08f280381c09427f381c09a27db81c0a027cb81c0a727b381c0ad2a1cbde6e0702d4e8d2778381c0bd3a447dd6e070320e951771381c0d93a54406950c1a4c20693041a4404690fe1a3bec68cf91a2bdc688f51a1bcc684f21a0bc0680ef19f3b867aed19e3b0674eb19cbac66eea19aba8668ea1993a4660e91973a4658e9194ba864eea1923a8644eb18fbac638ec18cbb462cef1893cc618f963ad09a2b016bab85baae1702b85c0b01702c45c0b3171381c0b6271381c0b9271b81c0bc271b81c0c0272381c0c4272381c0c9271b81c0cf271381c0d9200000000000000000074b81c0d82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨64,72,316,336,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 12857 :=
  Segment.checked (readColumns 128 0x7034c5cce0703349d0e0703209d2e0703149d4e0703089d6e0702fc9d6e0702f09d6e0702e89d6e0702dc9d6e0702d49d4e0702cc9d4e0702c89d2e0702c09d0e0702b89cee0702b49cce0702b09cae0702a89c6e0702a49c4e0702a09c0a816ea9c5b4a616ba985a4a6165298582a615c29c41e2e0703709f8e070360a0ae070354a1ae070348a28e07033ca34e070330a40e070324a4ae070318a54e07030ca5ce070300a66e0702f8a6ee0702eca76e0702e8a7ee0702e0a84e0702dca8ce0702d8a92e0702d8a98e0702d8a9ee0702d8aa2e0702d8aa8e0702dcaace0702dcab0e0702e4ab4e0702e8ab8e0702ecabce0702f4abee0702fcac2e070304ac4e07030cac4e070314ac6e070320ac8e070328ac8e070330ac8e07033cac8e070344ac8e070350ac8e070358ac6e070364ac4e070370ac2e01b03886bee71aebb06b6f11acbdc6aefd1aa4106a30b1a6c486911b1a0c985cee0703509dae0703309e2e0703189eae0703049eee0702f89f4e0702ec9fae0702e09fee0702d8a02e0702d4a08e0702cca0ce0702c8a12e0702c4a16e0702c0a1ae0702c0a1ee0702c4a24e0702c4a28e0702c8a2ce0702c8a32e0702cca36e0702d0a3ce0702d4a46e0702d8a54e0702dca72e0702e0a8f1389b81c0b93a7c5e2ee0702e4eab1a8d381c0ba3ad381c0bb2af381c0bb2b1381c0bb2b3381c0bc2b4b81c0bc2b6381c0bc2b7b81c0bc2b9381c0bc2bab81c0bb2bc381c0bb2bd381c0bb2beb81c0bb2bfb81c0bb2c0b81c0bc2c1b81c0bc2c2b81c0bd2c3b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13463 :=
  Segment.checked (readColumns 128 0x80381c08c460e0dfae07022d163637d381c08b458d4dece0702d56a8a450d11e2e0702d56a8a450cd1d6e070369a83236a8c45c030173381c030275b81c030278381c02f27a381c02f27c381c03027db81c03027fb81c030281381c031282b81c031284381c032285381c033286b81c034287b81c035289381c03728a381c03828b381c03a28c381c03b28d381c03d28e381c03f28eb81c04128fb81c043290381c046290b81c048291381c04b291b81c04e291b81c051291b81c054290b81c05728fb81c05b28eb81c05e28db81c06228c381c06628ab81c06a289b81c06f288381c073287381c078285b81c07d284381c082283381c087281b81c08c280381c09127f381c09727db81c09d27cb81c0a327b381c0a927a381c0b029f4e1e2e0702dce8d2c77381c0c03a4c8dd4e070328e971a71381c0da3a64486990d1a6420699021a63f8696f91a5bd8694f31a4bc0692ee1a43b068eea1a33a068ae61a2394684e31a0b88680e119f38067ae019db80674e019c381c0de29b381c0de29a381c0de299381c0de298381c0de297381c0de295b80652e0193380646e0190b8063ce018db80630e118ab88622e4186ba4610ef17f3e98cc2268af45b2bd1702f45c0bf171381c0c2271381c0c5271b81c0c8272381c0cd271b81c0d2271381c0da20000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨64,72,256,336,81920,98304⟩ := (cutB 296 (cutF 90112 (cutB 276 (cutF 86016 b0_ok b1_ok) b2_ok) (cutB 276 (cutF 94208 b3_ok (cutA 68 b4_ok b5_ok)) (cutF 94208 b6_ok b7_ok))) (cutF 90112 (cutB 316 b8_ok b9_ok) (cutB 316 (cutF 94208 b10_ok b11_ok) b12_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
