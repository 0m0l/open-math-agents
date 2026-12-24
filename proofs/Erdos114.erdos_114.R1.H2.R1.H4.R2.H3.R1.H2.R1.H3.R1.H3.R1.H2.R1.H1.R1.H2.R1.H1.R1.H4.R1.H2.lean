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
def b0 : Box := ⟨72,80,256,276,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14109 :=
  Segment.checked (readColumns 128 0x21ee0702dca1ee0702d0a1ce0702c8a1ce0702c0a1ce0702b4a1ae0702aca1ae0702a4a18e07029ca16e070294a14e07028ca10e070288a0ee070280a0ce07027ca08e070274a06e070270a02e07026c9fee0702689fae0702649f6e0702609f2e07025c9eee0702589eae0702589e4e0702549dee0702549d8e0702549d2e0702549cce0702549c6e0702549c09516da585aa96166a5c58a9715ea605e6e07036d649c37f381c0d8283381c0d5286b81c0d2289b81c0cf28cb81c0cc28f381c0ca291b81c0c8293b81c0c6295b81c0c4297b81c0c2299b81c0c129bb81c0c029d381c0c029eb81c0bf2a0381c0bf2a1b81c0bf2a3381c0c02a4381c0c02a5381c0c12a6b81c0c22a7b81c0c32a8381c0c42a9381c0c62a9b81c0c72aab81c0c92ab381c0cb2ab381c0cd2abb81c0cf2abb81c0d12abb81c0d32abb81c0d52abb81c0d72ab381c0d92ab381c0dc2aab81c0de2aa3846a4e51a8ba869eee1a63cc694f91a33fc6870619f43466f1710000076381c0d4279b81c0ce27c381c0ca27eb81c0c7280381c0c5282381c0c4283b81c0c3285b81c0c1287381c0c0289381c0c028b381c0bf28d381c0be28f381c0bd291381c0bc293b81c0bb296381c0bb298b81c0ba29bb81c0b929eb81c0b72a1381c0b62a4381c0b52a6b81c0b32a9381c0b22ab381c0b02adb81c0ae2afb81c0ad2b1381c0ac2b2b81c0ab2b4381c0aa2b5b81c0a92b7381c0a82b8b81c0a82b9b81c0a72bb381c0a72bc381c0a72bdb81c0a82beb81c0a82bfb81c0a92c0b81c0ab2c1b81c0ac2c2b81c0ae2c3381c0b02c4381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12858 :=
  Segment.checked (readColumns 128 0x85381c037283b81c036281b81c03427f381c08a450ccdf2e0702291433379b81c0b55aa251232475b81c0da6b0c4dae30171381c030274b81c030277b81c03027a381c03027cb81c03027f381c030281381c031283381c032285381c032286b81c033288b81c03428a381c03528bb81c03628d381c03828e381c03928f381c03b290381c03d291381c03f291b81c041292381c043292b81c045293381c048293b81c04a293b81c04d293b81c050293b81c053292b81c056291b81c059290381c05d28f381c06028db81c06428c381c06828ab81c06c289381c070287b81c075286381c079284b81c07e283b81c082282381c087281381c08c280381c09127eb81c09627db81c09c27cb81c0a127bb81c0a727ab81c0ad279b81c0b3278381c0ba276b81c0c229cc85d2e070330e771819dc486750f19cc306710a19b41c66b06199c1066303197c0c65b02195c086530319340c64904190c1463b0718c42c40000000000018eb1168aac5b0a816ea9c5c0a6171381c0a5271b81c0a6272381c0a6272b81c0a7272b81c0a8273381c0aa273b81c0ac273b81c0ae273b81c0b1274381c0b4273b81c0b7273b81c0bb273381c0bf273381c0c4272381c0c9271b81c0d0270370401faee180b94608e0183381c0dd283b81c0da284b81c0d6285381c0d3285b81c0d0286381c0cd286b81c0ca286b81c0c7287381c0c4287381c0c1287b81c0bf287b81c0bc287b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨72,80,256,276,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13961 :=
  Segment.checked (readColumns 128 0x216e0702e8a16e0702dca16e0702d4a14e0702cca14e0702c0a12e0702b8a12e0702b0a10e0702a8a0ee0702a0a0ce070298a0ae070294a08e07028ca04e070288a02e0702849fee07027c9fce0702789f8e0702749f4e0702709f0e07026c9ece0702689e8e0702689e4e0702649dee0702649d8e0702649d4e0702649cee0702649c8e0702649c09916ea645b09a1692685949b16126c5729d17a381c0db54a9cdfce070360a0ce070354a1ae070348a28e07033ca32e070334a3ee07032ca48e070324a50e07031ca58e070314a60e070310a68e07030ca70e070308a76e070304a7ce070304a84e070304a88e070304a8ee070304a94e070308a98e070308a9ce07030caa0e070310aa4e070314aa8e07031caaae070320aace070328aaee070330ab0e070338ab0e070340ab2e070348ab2e070350ab2e070358ab0e070360ab0e070368aaee070370aace01aab886a8e61a93ac6a0f01a73d4696fb1a44046890719fc3c6711910000076b81c0d327a381c0cd27cb81c0c927f381c0c6281381c0c4282b81c0c2284b81c0c1286381c0c0288381c0bf289b81c0be28bb81c0bd28db81c0bc28fb81c0bb292381c0ba294381c0ba296b81c0b9299b81c0b829c381c0b729f381c0b62a2381c0b52a4b81c0b42a7b81c0b32aa381c0b12ac381c0b02aeb81c0ae2b0b81c0ad2b2381c0ac2b3b81c0ab2b5381c0aa2b6b81c0aa2b8381c0a92b9b81c0a82bb381c0a82bc381c0a82bdb81c0a82beb81c0a82bfb81c0a92c0b81c0aa2c1b81c0ab2c2b81c0ad2c3b81c0ae2c4b81c0b02c5381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12638 :=
  Segment.checked (readColumns 128 0x214e0700d0a0ee0700cca06e070225123237f381c089448c4df2e0702211030379b81c0b45a221102f475b81c0db6a8bcdae2e171381c02e274b81c02e277b81c02d27a381c02e27cb81c02e27eb81c02e280b81c02f282b81c02f284b81c030286b81c031288381c032289b81c03328b381c03428cb81c03528db81c03728eb81c03928fb81c03b290381c03d291381c03f291b81c041291b81c043292381c046292381c048292381c04b292381c04e292381c051291381c054290381c05728eb81c05b28db81c05e28c381c06228b381c066289b81c06a288381c06f287381c073285b81c077284b81c07c283b81c081282381c086281381c08b280381c09027f381c09527e381c09b27d381c0a027c381c0a627b381c0ac27a381c0b2278b81c0b9277381c0c22994a9d4e070330e711d19cc5c6711419b44466b0f19a4346650b198c2865f09196c2065708194c2064f081924206430a18ec2c6330e1000000000000063abc5a2aa16ba9c5b8a51702905c0a4171b81c0a4272381c0a5272381c0a6272b81c0a7273381c0a9273381c0ab273b81c0ad273b81c0b0273b81c0b3273b81c0b6273b81c0ba273381c0be272b81c0c3272381c0c9271b81c0d02703704001f4ea17f38c602e0181b81c0dc282381c0d9283381c0d6283b81c0d3284381c0d0284381c0cd284b81c0ca285381c0c7285381c0c4285b81c0c2285b81c0bf285b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨72,80,276,296,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13482 :=
  Segment.checked (readColumns 128 0x208e070300a08e0702f4a08e0702e8a08e0702e0a08e0702d8a08e0702cca08e0702c4a06e0702bca06e0702b4a04e0702aca02e0702a4a00e07029c9fee0702989fce0702909f8e07028c9f6e0702889f4e0702849f0e07027c9ece0702789e8e0702789e4e0702749e0e0702709dce07026c9d8e07026c9d4e0702689cee0702689cae0702689c4e0702689bc9a16ca685a49b16426c5809c15ba785e4e0703709fae070360a0ae070354a18e070348a26e07033ca30e070330a3ce070328a46e07031ca4ee070314a58e07030ca60e070304a68e0702fca70e0702f8a76e0702f4a7ce0702f0a84e0702f0a8ae0702f0a8ee0702f0a94e0702f4a98e0702f4a9ee0702f8aa2e0702fcaa6e070300aaae070304aace070308ab0e070310ab2e070318ab4e070320ab4e070328ab6e070330ab6e070338ab6e070344ab6e07034cab6e070354ab6e07035cab4e070368ab2e070370ab0e01abb886aae71a9bb06a2f11a7bdc698fd1a44106890c19f45866724100075381c0d4277b81c0cd279b81c0ca27bb81c0c727d381c0c427eb81c0c3280381c0c1281b81c0c0283381c0bf284b81c0bf286381c0be287b81c0be289381c0bd28ab81c0bd28c381c0bd28db81c0bd28fb81c0bd291b81c0bc294b81c0bc297b81c0bb29bb81c0bb29f381c0ba2a3381c0b92a6381c0b82a9381c0b72abb81c0b72adb81c0b62af381c0b52b1381c0b42b2b81c0b32b4b81c0b22b6381c0b22b7b81c0b12b8b81c0b12ba381c0b02bbb81c0b02bcb81c0b02bdb81c0b02bf381c0b12c0381c0b22c1381c0b32c1b81c0b42c2b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12580 :=
  Segment.checked (readColumns 128 0x83b81c039282381c038280b81c08c460dcdfae07022d163637c381c0b65b22d1635479381c0b55aa291434475381c0db6a0ccdae321700c85d0e0700c49dce0700c49e6e0700c49f0e0700c49f8e0700c8a00e0700c8a06e0700cca0ee0700cca14e0700d0a1ae0700d4a20e0700d8a26e0700dca2ce0700e0a30e0700e8a36e0700eca3ae0700f4a3ee0700fca42e070104a46e07010ca46e070114a48e070120a48e070128a48e070134a48e070140a48e07014ca44e070158a40e070164a3ce070174a38e070180a32e070190a2ee0701a0a28e0701b0a22e0701c0a1ce0701d4a18e0701e4a12e0701f8a0ce07020ca08e070220a02e0702349fee0702489f8e07025c9f4e0702749f0e0702889ece0702a09e6e0702b89e2e0702d49dee0702f09d8e070310a712974381c0ce39ec7467d1619f44867b0d19ec246790519dc08674ff19cbf4670fb19b3e466af819a3dc664f6198bd465ef5196bd0656f41953d0650f41933d4646f5190bd863ef718e3e0634f918b3e8624fc186c0040000198b616b2c45b8af1702b85c0ae1702bc5c4e0702c09c4e0702c49c6e0702cc9c6e0702d49c8e0702dc9c8e0702e89c8e0702f89c8e0703089c8e0703189c6e07032c9c4e0703489c0dd1000000078b905ece017c381c0dc27db81c0d827e381c0d527f381c0d227fb81c0ce280381c0cb280b81c0c8281381c0c5281b81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨72,80,256,276,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13827 :=
  Segment.checked (readColumns 128 0x20ee0702f4a0ee0702e8a0ce0702e0a0ce0702d8a0ce0702d0a0ae0702c4a0ae0702bca08e0702b4a06e0702aca04e0702a8a02e0702a0a00e07029c9fee0702949fae0702909f8e07028c9f4e0702889f0e0702849eee0702809eae07027c9e6e0702789e2e0702749dce0702749d8e0702709d2e0702709cee0702709c8e0702709c09d16f2745b49d16a27859c9f162a7c57ca015a2905e8e07036c9fee070360a0ee070354a1ce070348a28e070340a34e070334a40e07032ca4ae070328a52e070320a5ce070318a64e070314a6ae070310a72e07030ca7ae07030ca80e070308a86e070308a8ce070308a90e07030ca96e07030ca9ae070310aa0e070314aa4e070318aa6e07031caaae070320aaee070324ab0e07032cab2e070334ab2e070338ab4e070340ab4e070348ab4e070350ab4e070358ab4e070364ab4e07036cab2e070374ab0e01abb8c6ace81aa3b46a4f11a83dc69afc1a540868d091a0c406751a10000076b81c0d327ab81c0cc27d381c0c827fb81c0c5281b81c0c3283381c0c1285381c0bf287381c0be288b81c0bd28ab81c0bc28cb81c0bb28eb81c0ba290b81c0b9292b81c0b9295381c0b8297b81c0b729a381c0b629d381c0b62a0381c0b52a3381c0b42a5b81c0b32a8381c0b22aab81c0b12ad381c0af2af381c0ae2b1b81c0ad2b3381c0ac2b4b81c0ac2b6381c0ab2b7b81c0aa2b9381c0aa2bab81c0a92bc381c0a92bd381c0a92beb81c0a92bfb81c0a92c0b81c0aa2c2381c0ab2c3381c0ac2c4381c0ad2c4b81c0af2c5b81c0b12c6381c0b32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12419 :=
  Segment.checked (readColumns 128 0x214e0700c8a0ee0700c4a06e070221103037f381c088440bcdf2e0702d16887438b91e6e0702d16887438b51d6e07036da82c36b8b05c4e0700ac9d2e0700ac9dee0700ac9e8e0700ac9f2e0700ac9fae0700b0a02e0700b0a0ae0700b4a10e0700b8a18e0700b8a1ee0700bca24e0700c4a2ae0700c8a30e0700cca34e0700d4a38e0700dca3ce0700e0a3ee0700e8a40e0700f4a42e0700fca44e070104a44e070110a44e070118a44e070124a44e070130a42e07013ca3ee070148a3ae070154a36e070164a32e070174a2ce070180a28e070190a24e0701a4a1ee0701b4a1ae0701c4a16e0701d8a12e0701e8a0ee0701fca0ae070210a06e070224a02e07023c9fee0702509fae0702649f6e07027c9f2e0702949eee0702ac9eae0702c49e4e0702e49dee0703049d4e07032ca652519ac746691a199c5c66515198c4c65f111974406590f1954386510e1934386470e19043c63911100000000000000063ab45a0a816ba945b8a417028c5c0a3171381c0a3271b81c0a4272381c0a5272b81c0a6273381c0a8273381c0aa273b81c0ac273b81c0af273b81c0b2273b81c0b5273b81c0b9273381c0be272b81c0c3272381c0c8271b81c0d027037040001ece917db8c5fae017fb81c0dc280b81c0d9281381c0d6281b81c0d3282381c0d0282b81c0cd282b81c0ca283381c0c7283381c0c5283b81c0c2283b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨72,76,256,276,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14271 :=
  Segment.checked (readColumns 128 0x20ae0702f8a08e0702f0a08e0702e8a08e0702e0a06e0702d8a06e0702cca04e0702c8a02e0702c0a00e0702b89fee0702b09fce0702ac9fae0702a49f8e0702a09f4e0702989f2e0702949eee0702909ece07028c9e8e0702889e6e0702849e2e0702809dee07027c9dae07027c9d4e0702789d0e0702789cae0702789c6e0702789c09e16ea785b49e16b2785a29f16527c586a0175b81c0dc5ca8cdf2e07035ca06e070350a16e070344a24e07033ca30e070330a3ce070328a46e070320a50e070318a58e070314a62e070310a6ae07030ca70e070308a78e070304a7ee070304a86e070304a8ce070304a90e070304a96e070308a9ae070308aa0e07030caa4e070310aa8e070314aace070318aaee070320ab2e070324ab4e07032cab6e070330ab6e070338ab8e070340ab8e070348ab8e070350ab8e07035cab8e070364ab8e07036cab6e070378ab4e01acb906b0e91ab3b46a8f21a93dc69efd1a640c691091a1c4067b1a1000073381c0da279381c0ce27cb81c0c827f381c0c4281b81c0c1283b81c0bf285b81c0bd287b81c0bb289381c0ba28b381c0b928d381c0b828f381c0b7291381c0b6293b81c0b6295b81c0b5298381c0b429b381c0b329db81c0b32a0b81c0b22a3b81c0b12a6381c0b02a8b81c0af2ab381c0ae2adb81c0ad2afb81c0ac2b1b81c0ab2b3b81c0aa2b5381c0a92b6b81c0a82b8b81c0a82ba381c0a72bb381c0a62bcb81c0a62be381c0a62bf381c0a62c0b81c0a62c1b81c0a62c2b81c0a72c3b81c0a82c4b81c0a92c5b81c0ab2c6b81c0ac2c7381c0af2c8381c0b12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12989 :=
  Segment.checked (readColumns 128 0x86381c02f284381c02e282381c086430b0dfee0702190c2b37d381c086430acde8e0702cd6685428a91d8e070355aaca652cd6685428a59b629173381c029276381c028279381c02827bb81c02827e381c029280381c029282381c02a284381c02a285b81c02b287b81c02c289381c02d28ab81c02e28c381c02f28db81c03128eb81c03228fb81c034290381c036290b81c038291381c03a291b81c03c291b81c03f292381c041292381c044291b81c047291b81c04a291381c04d290381c05028f381c05328e381c05728d381c05b28c381c05e28b381c06228a381c066289381c06b288381c06f287381c074286381c078285381c07d284381c082283381c087282381c08d281381c092280381c09827f381c09d27e381c0a327d381c0aa27c381c0b027b381c0b8279381c0c0276b81c0cb29b47c66d1a19b45c66b1519a44866711198c3c6610e19743465b0d195c306530c193c3064b0d19143463f0f18dc4440000000000018ea9167a905aca216da805c09f17027c5c6e07027c9c8e0702809cae0702849cce0702889cce0702909cee0702949d0e0702a09d0e0702a89d0e0702b49d0e0702c09d0e0702d09d0e0702e09d0e0702f09cee0703049cce07031c9c8e07033c9c0db1007a3c45f6e817eb8c5fee0180381c0dd280b81c0db281381c0d8281b81c0d5281b81c0d3282381c0d0282381c0cd282b81c0cb282b81c0c8282b81c0c5282b81c0c3282b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨76,80,256,276,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14291 :=
  Segment.checked (readColumns 128 0x82381c0bf282381c0bd281b81c0bb281b81c0b8281b81c0b6281381c0b4280b81c0b2280b81c0b0280381c0ae27fb81c0ad27f381c0ab27eb81c0aa27e381c0a827d381c0a727cb81c0a527c381c0a427b381c0a327a381c0a2279b81c0a1278b81c0a0277b81c09f276b81c09e275b81c09e274b81c09e273381c09d272381c09d2702745bc9d16da745ae9e169a7859a9f16327c57ca017ab81c0d957a9cdfee070354a10e070348a1ee07033ca2ce070334a38e07032ca42e070324a4ce07031ca56e070314a5ee070310a66e07030ca6ee070308a76e070304a7ce070304a84e070300a8ae070300a90e070300a96e070304a9ae070304aa0e070308aa4e07030caa8e070310aace070314ab0e070318ab2e070320ab4e070324ab6e07032cab8e070334abae07033cabae070344abce07034cabce070354abce07035cabae070364abae070370ab8e070378ab6e11ad3946b0ea1abbb86aaf31a93e06a0fe1a64106930a1a244867b1b1000077b81c0d127b381c0ca27e381c0c5280b81c0c2282b81c0bf284b81c0bd286381c0bc288381c0ba28a381c0b928c381c0b828db81c0b728fb81c0b6292381c0b6294381c0b5296b81c0b4299381c0b329c381c0b329eb81c0b22a1b81c0b12a4b81c0b02a7381c0af2a9b81c0ae2ac381c0ad2ae381c0ac2b0b81c0ab2b2b81c0aa2b4381c0a92b5b81c0a92b7b81c0a82b9381c0a72bab81c0a72bbb81c0a62bd381c0a62beb81c0a62bfb81c0a62c1381c0a62c2381c0a72c3381c0a72c4381c0a92c5381c0aa2c6381c0ac2c6b81c0ae2c7b81c0b02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13024 :=
  Segment.checked (readColumns 128 0x21ae0700c0a14e0700b8a0ce07021d0e2d380b81c086430b0df8e0702190c2b37bb81c0b359a150a2a477b81c0ca652cd6685428a95c8e06b8a49c4e0700a49d4e0700a49dee0700a49eae0700a49f2e0700a49fce0700a4a04e0700a4a0ce0700a8a14e0700aca1ae0700b0a20e0700b4a28e0700b8a2ee0700bca34e0700c0a38e0700c8a3ce0700cca3ee0700d4a42e0700dca44e0700e4a46e0700eca46e0700f8a48e070100a48e07010ca48e070114a46e070120a46e07012ca42e070138a3ee070148a3ae070154a36e070164a32e070174a2ee070180a2ae070194a26e0701a4a22e0701b4a1ee0701c8a18e0701d8a14e0701eca10e070200a0ce070214a0ae070228a06e070240a02e0702549fee07026c9fae0702849f6e07029c9f2e0702b49eee0702d09e8e0702f09e0e070318a6b2274381c0d439bc6866d1719ac5466b1219a4406650f198c346610c1974306590b19542c6530b19342c6490b19143063f0d18dc3c400000000000190aa1682985aca316e2885c0a11702845c6e0702849c8e0702889cae07028c9cae0702909cce0702989cee0702a09cee0702a89d0e0702b49d0e0702bc9d0e0702cc9d0e0702dc9d0e0702ec9cee0702fc9cce0703149cae0703309c6e0703548001f0eb17db945fae117f381c0de280381c0dc280b81c0d9280b81c0d6281381c0d4281b81c0d1281b81c0ce281b81c0cc282381c0c9282381c0c6282381c0c4282381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨72,80,276,296,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14006 :=
  Segment.checked (readColumns 128 0x1fce0703109fee0703049fee0702f89fee0702f09fee0702e49fee0702dc9fee0702d09fee0702c89fce0702c09fce0702b89fae0702b09f8e0702a89f6e0702a49f4e07029c9f2e0702989eee0702909ece07028c9e8e0702889e6e0702849e2e0702809dee07027c9dae0702789d6e0702749d2e0702749cee0702709c8e07026c9c4e07026c9be9b16da6c5ac9b167a7058e9c1602705709e17a381c0db27fb81c0d7283b81c0d4287b81c0d128ab81c0cf28db81c0cc290b81c0c9293381c0c7295381c0c5297b81c0c3299b81c0c129bb81c0c029db81c0be29f381c0be2a1381c0bd2a2b81c0bd2a4381c0bc2a5b81c0bd2a6b81c0bd2a8381c0bd2a9381c0be2aa381c0bf2ab381c0c02ac381c0c22ad381c0c32adb81c0c52ae381c0c72aeb81c0c92af381c0cb2af381c0cd2afb81c0cf2afb81c0d12afb81c0d32afb81c0d62af381c0d82af381c0db2aeb81c0dd2ae3806b6e41ad3a06b0ed1ab3c86a8f71a8bf069d021a5c2468f101a0c606712310076381c0d2279b81c0ca27bb81c0c527e381c0c227fb81c0bf281b81c0bd283381c0bb285381c0ba286b81c0b9288381c0b8289b81c0b728bb81c0b728d381c0b628f381c0b6291381c0b6293381c0b6295b81c0b6298b81c0b629bb81c0b529f381c0b52a2b81c0b52a5b81c0b42a8381c0b42ab381c0b32ad381c0b22afb81c0b22b1381c0b22b3381c0b12b4b81c0b12b6381c0b02b7b81c0b02b9381c0af2bab81c0af2bbb81c0af2bd381c0af2be381c0af2bfb81c0af2c0b81c0af2c1b81c0b02c2b81c0b12c3b81c0b22c4b81c0b42c5381c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13099 :=
  Segment.checked (readColumns 128 0x84381c034282b81c033280b81c089448c8dfae070225123137c381c0b45a2211030479381c0b45a221102f475b81c0db6a0b8dac2d1700b45d0e0700b49dce0700b09e6e0700b09eee0700b49f8e0700b4a00e0700b4a06e0700b8a0ee0700b8a14e0700bca1ae0700c0a20e0700c4a26e0700c8a2ce0700d0a32e0700d4a38e0700dca3ce0700e0a42e0700e8a46e0700f0a48e0700f8a4ae070104a4ce07010ca4ce070114a4ee070120a4ee07012ca4ce070138a4ae070144a46e070150a42e070160a3ce07016ca38e07017ca32e07018ca2ce07019ca28e0701aca22e0701c0a1ee0701d0a18e0701e4a12e0701f8a0ee070208a0ae070220a04e070234a00e0702489fce0702609f8e0702749f2e07028c9eee0702a89eae0702c09e4e0702e0a7d2977b81c0c03a0c81d4e07032ce85181a1c446850e1a0c28683071a041067f0119f3fc67afd19dbf0674fa19cbe4670f819b3e066af7199bd8662f61983d865cf61963d8654f61943d864cf61923dc644f718fbe0638f918cbe862afb188bf8400184b7167abc5aeac16e2ac5c0ab1702ac5c0ab171381c0ac271381c0ae271b81c0b0271b81c0b2272381c0b5272381c0b8272381c0bc272381c0c0272381c0c4272381c0ca271b81c0d12703704000000001e0e217a381c0de27b381c0da27c381c0d627d381c0d327db81c0d027e381c0cd27eb81c0c927f381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨72,80,276,296,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13832 :=
  Segment.checked (readColumns 128 0x1f2e0703209f2e0703189f4e07030c9f4e0703009f4e0702f49f4e0702ec9f4e0702e09f4e0702d89f4e0702d09f2e0702c89f0e0702c09f0e0702b89eee0702b49ece0702ac9eae0702a89e6e0702a09e4e07029c9e0e0702989dee0702949dae0702909d8e07028c9d4e0702889d0e0702849cce0702849c8e0702809c0a016fa7c5b69f16ba805a4a0165a80586a115e288562a617ab81c0db27fb81c0d7284381c0d4287b81c0d128b381c0cf28e381c0cc290b81c0ca293b81c0c8295b81c0c6298381c0c429a381c0c229c381c0c129e381c0c029fb81c0bf2a1b81c0bf2a3381c0be2a4b81c0be2a6381c0be2a7b81c0be2a8b81c0bf2aa381c0c02ab381c0c02ac381c0c22acb81c0c32adb81c0c42aeb81c0c62af381c0c82afb81c0ca2afb81c0cc2b0381c0ce2b0381c0d02b0381c0d22b0381c0d42b0381c0d72b0381c0d92afb81c0dc2afb81c0de2af3846b8e51adba86b2ee1ac3cc6aaf91a9bf86a1041a6428691121a14686732610076381c0d1279b81c0c927c381c0c527eb81c0c1280b81c0be282381c0bc284381c0ba285b81c0b8287381c0b7289381c0b628ab81c0b628c381c0b528e381c0b4290381c0b4291b81c0b4294381c0b4296b81c0b4299381c0b429cb81c0b42a0381c0b32a3381c0b32a6b81c0b32a9381c0b22ac381c0b22ae381c0b12b0b81c0b12b2381c0b12b4381c0b12b5b81c0b02b7381c0b02b8b81c0b02ba381c0af2bbb81c0af2bd381c0af2be381c0af2bfb81c0af2c0b81c0af2c1b81c0b02c2b81c0b02c3b81c0b12c4b81c0b22c5b81c0b42c6b81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12938 :=
  Segment.checked (readColumns 128 0x84381c032282b81c089448c4e02e070221102f37eb81c087438b8df0e0702d16887438b51e4e07032994b359a190c2c575b81c0dc698b0dac2b1700a85d0e0700a89dae0700a89e4e0700a89eee0700a89f6e0700a89fee0700aca06e0700aca0ce0700b0a14e0700b4a1ae0700b8a20e0700bca26e0700c0a2ae0700c4a30e0700cca34e0700d0a3ae0700d8a3ee0700e0a42e0700e8a44e0700f0a46e0700f8a48e070104a48e07010ca48e070118a48e070124a48e070130a44e07013ca40e070148a3ce070158a38e070168a34e070174a2ee070184a2ae070194a26e0701a8a20e0701b8a1ce0701cca18e0701dca12e0701f0a0ee070204a0ae070218a06e07022ca02e0702449fee0702589f8e0702709f4e0702889f0e0702a49ece0702bc9e6e0702dc9dee070300a7b2575b81c0ca3a0470683151a04486810e19fc2c67d0819ec186790319dc046750019cbf8670fd19bbf066afb19a3e8664fa198be465ef91973e0658f81953e0650f81933e0648f91913e4640f918ebe8634fb18bbf0626fe186c084018ab31682b45aeab16e2a45c0a91702a45c0aa171381c0ab271381c0ad271b81c0af271b81c0b1271b81c0b4272381c0b7272381c0bb272381c0bf272381c0c4272381c0c9271b81c0d0270370400000000001d4e4177b81c0de279381c0d927a381c0d627b381c0d227bb81c0cf27c381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨72,80,296,316,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13471 :=
  Segment.checked (readColumns 128 0x1f0e0703249f2e0703189f4e07030c9f6e0703009f6e0702f49f8e0702e89f8e0702dc9fae0702d49f8e0702cc9f8e0702c49f8e0702b89f6e0702b49f4e0702ac9f2e0702a49f0e07029c9eee0702989ece0702909eae07028c9e6e0702889e4e0702849e0e0702809dce07027c9dae0702789d6e0702749d0e0702709cce0702709c8e07026c9c09b16f2685b29a16926859299160a645709b179b81c0dc55a84dfae070360a0ce070354a1ae070344a26e070338a32e07032ca3ee070320a48e070314a50e070308a5ae0702fca62e0702f4a6ae0702eca72e0702e4a7ae0702e0a80e0702dca86e0702d8a8ce0702d8a92e0702d8a98e0702dca9ce0702dcaa2e0702e0aa6e0702e4aaae0702e8aaee0702ecab2e0702f4ab4e0702f8ab8e070300abae07030cabce070314abce07031cabee070324abee07032cabee070338abee070340abee07034cabee070354abce070360abce070368abae070374ab8e01ad3906b2e81abbb46aaf31a93e469eff1a641c6910e1a1c5c677221074b81c0d3277381c0cc278b81c0c827a381c0c427bb81c0c127d381c0bf27e381c0bd27fb81c0bc281381c0bb282381c0ba283b81c0b9284b81c0b9286381c0b9287381c0b9288b81c0b9289b81c0ba28b381c0ba28c381c0ba28e381c0bb290381c0bb293381c0bb297381c0bb29cb81c0bb2a1b81c0bb2a5b81c0bb2a8b81c0ba2aab81c0ba2acb81c0ba2aeb81c0b92b0b81c0b92b2381c0b82b4381c0b82b5b81c0b72b7381c0b72b8b81c0b62b9b81c0b62bb381c0b62bc381c0b62bd381c0b62be381c0b62bfb81c0b72c0381c0b82c1381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13137 :=
  Segment.checked (readColumns 128 0x20ae0700f0a04e0702391c3b37fb81c08d468e4df6e070231183837bb81c0b65b2311837478b81c0cb65ad96c8b458d95d4e070371a63536b0d05c034174381c033276b81c033279381c03327b381c03327d381c03327f381c033280b81c034282b81c034284381c035285b81c036287381c037288b81c038289b81c03928b381c03b28c381c03c28db81c03e28eb81c03f28fb81c041290b81c043291b81c045292381c048293381c04a294381c04c294381c04f294381c052293381c055292b81c058291b81c05c290b81c05f28f381c06328db81c06728c381c06b28ab81c06f289381c073287b81c078286381c07c284b81c081283381c086282381c08b280b81c09027f381c09627db81c09b27cb81c0a127b381c0a727a381c0ad278b81c0b429ecc9dee0702ece872876381c0c33a2c7dd0e070334e8f161a443c68f0a1a3c1468d001a33f068af81a23d4686f21a13c0682ee1a03b067eeb19f3a4678e819db9c672e619c39866ce519ab94666e4198b9065ee4196b90658e419539064ee5192b94644e618fb9c638e818cba462cea189bac61eec1853c4604fa1065af45aab916e2dc5c0b71702e05c0ba1702f05c4e0702f89c4e0703049c4e0703109c6e0703209c6e0703349c4e07034c9c0dd1000000000000075b81c0de278381c0d9279b81c0d427ab81c0d027bb81c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨72,80,316,336,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13222 :=
  Segment.checked (readColumns 128 0x1d0e07034c9d6e0703389dce0703249e0e0703149e2e0703089e4e0702f89e6e0702ec9e6e0702e49e8e0702d89e8e0702d09e8e0702c89e6e0702c09e6e0702b89e4e0702b09e2e0702a89e0e0702a09dee07029c9dce0702949dae0702909d8e07028c9d4e0702889d0e0702849cce0702809c8e07027c9c4e0702789c09d16e2745b09c168a705909b16026c5709b179b81c0dc56280dfae070360a0ce070350a1ae070344a28e070334a34e070324a3ee070318a48e070308a52e0702fca5ce0702eca64e0702e0a6ce0702d8a74e0702d0a7ce0702cca82e0702c8a8ae0702c4a90e0702c4a96e0702c4a9ae0702c4aa0e0702c4aa6e0702c8aaae0702ccaaee0702d0ab2e0702d8ab6e0702dcabae0702e4abce0702ecabee0702f4ac0e070300ac2e070308ac4e070310ac6e07031cac6e070324ac6e070330ac6e070338ac6e070344ac6e07034cac4e070358ac4e070364ac2e07036cac0e070378abee21aeb986b8eb1ad3c46b0f61ab3f46a7041a842c699131a3c706772d74381c0d3376381c0cb278381c0c6279381c0c227ab81c0bf27bb81c0bc27cb81c0ba27db81c0b827f381c0b6280381c0b5281381c0b4282381c0b3283381c0b3284381c0b3285381c0b3286381c0b4287381c0b4288381c0b5289b81c0b628ab81c0b728bb81c0b828db81c0b928fb81c0ba294b81c0bb29ec3a1ce0702ece91148a381c0bc3a745e2ee0702f4ea7198cb81c0bd3abb81c0bd2ae381c0bd2afb81c0bd2b1b81c0bd2b3381c0bd2b4b81c0bc2b6381c0bc2b7b81c0bc2b9381c0bb2ba381c0bb2bbb81c0bb2bcb81c0bb2bdb81c0bb2beb81c0bc2bfb81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13603 :=
  Segment.checked (readColumns 128 0x81381c03f27fb81c08f478f8dfae0702391c3c37cb81c08e470ecdeae0702dd6e8d468e91e0e07033198b75ba351a39574b81c0dc690e0dac371700d85cee0700d89d8e0700d49e0e0700d49eae0700d49f0e0700d49f8e0700d49fee0700d8a04e0700d8a0ce0700dca10e0700e0a16e0700e0a1ce0700e4a22e0700e8a26e0700f0a2ae0700f4a30e0700fca34e070100a38e070108a3ce070110a40e070118a42e070120a46e070128a48e070134a4ce07013ca4ee070148a4ee070154a4ee070160a4ee07016ca4ae07017ca44e070188a3ee070198a38e0701a8a32e0701b8a2ce0701c8a26e0701dca1ee0701eca18e070200a12e070214a0ce070228a06e07023ca00e0702509fae0702689f4e07027c9eee0702949e8e0702b0a8b3179381c0b33a4ca5dee0702e8e972275b81c0c23a6469cee070334e9d121a742869d051a73fc69afa1a6bd4698f11a5bb8696eb1a53a4692e61a439068ee31a3384688e01a1b80684e070378a80e070374a7ee070370a7ae070370a78e070370a74e07036ca70e07036ca6ee07036ca6ae07036ca66e07036ca62e07036ca5ce070370a58e070370a52e070370a4ce070374a48e070374a42e070378a3ce070378a36e018c38062ae018938061ce1185b9060cea17f3cc401c0de6c3149c0c51703185c4e0703249c4e0703309c6e0703409c6e0703549c0dd1000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨72,80,296,316,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 14026 :=
  Segment.checked (readColumns 128 0x1e2e07033c9e4e07032c9e8e0703209eae0703149ece0703089ece0702fc9eee0702f09eee0702e49eee0702dc9eee0702d09eee0702c89ece0702c09ece0702b89eae0702b09e8e0702ac9e6e0702a49e4e07029c9e2e0702989e0e0702949dce07028c9dae0702889d6e0702849d2e0702809cee07027c9cae0702789c6e0702749c09d16f2705b69b16b26c5a09b1642685829a15d26c5e8e07036d5c9f37fb81c0d7284381c0d4287b81c0d128b381c0cd28e381c0ca290b81c0c7293381c0c4295b81c0c2298381c0bf29a381c0bd29c381c0bb29e381c0b92a0381c0b82a1b81c0b72a3381c0b72a4b81c0b62a6381c0b72a7b81c0b72a9381c0b72aa381c0b82ab381c0b92ac381c0ba2ad381c0bb2ae381c0bd2af381c0bf2afb81c0c12b0381c0c32b0b81c0c52b1381c0c72b1381c0ca2b1b81c0cc2b1b81c0cf2b1b81c0d12b1b81c0d32b1b81c0d62b1381c0d92b0b81c0db2b0b81c0de2b03846bce51aeba86b6ee1ad3cc6aef91aabf86a5041a7c28697111a346067f24175381c0d1278b81c0c927ab81c0c427cb81c0c027e381c0bc27fb81c0ba281381c0b7282b81c0b5284381c0b4285b81c0b3287381c0b2288b81c0b128a381c0b128bb81c0b128d381c0b128eb81c0b2290381c0b2292381c0b3295381c0b3298b81c0b429cb81c0b42a1381c0b52a5381c0b52a8381c0b52aab81c0b52ad381c0b52af381c0b52b1381c0b52b2b81c0b52b4381c0b52b5b81c0b52b7381c0b52b8b81c0b52ba381c0b52bbb81c0b42bcb81c0b42be381c0b42bf381c0b42c0381c0b52c1381c0b52c2381c0b62c3381c0b72c4381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13652 :=
  Segment.checked (readColumns 128 0x82b81c037281b81c08b458d4dfee070229143437e381c08a450ccdeee0702d56a89448c91e4e07032d96b55aa251231575381c0dc698c0dac2f1700bc5cee0700b89dae0700b89e4e0700b89ece0700b89f4e0700b89fce0700bca02e0700bca0ae0700c0a10e0700c0a16e0700c4a1ce0700c8a22e0700cca28e0700d0a2ce0700d8a32e0700dca36e0700e4a3ce0700eca40e0700f4a44e0700fca48e070104a4ce07010ca50e070114a54e070120a56e070128a56e070134a52e070140a50e070150a4ce07015ca48e070168a42e070178a3ce070188a36e070198a30e0701a8a2ae0701b8a24e0701cca1ee0701dca18e0701f0a14e070204a0ee070218a08e07022ca04e0702449fee0702589f8e0702709f4e0702889eee0702a0a87307ab81c0af3a3ca1e4e0702dce912177381c0c03a5469d2e07032ce97121a5c30697071a540c692ff1a4bf0690f91a3bd868cf41a2bc8688f01a1bbc684ed1a0bb067eeb19f3a867ae919dba0674e719c39c66ce619ab98666e6198b9865ee6196b98656e619439c64ce7191b9c640e818eba4636e918c3a8628eb188bb8618f31823f188bc2682d85aeb416eacc5c0b41702d45c0b71702e45c4e0702f09c4e0702fc9c6e0703089c6e0703189c6e07032c9c6e0703489c0dc1000000000000000075b81c0d9277381c0d32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨72,80,296,316,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13772 :=
  Segment.checked (readColumns 128 0x1c0de174381c0d5275b81c0d0276b81c0cc277b81c0c8278381c0c5278b81c0c1279381c0be279381c0bc279381c0b9279381c0b7278b81c0b5278b81c0b3278381c0b1278381c0af277b81c0ad277381c0ac276b81c0aa276381c0a9275381c0a8274b81c0a6273b81c0a5273381c0a4272381c0a3271381c0a22702885bca116da805aea01692805989f16227c57a9f15aa845eae07036ca00e07035ca10e070350a20e070344a2ee070338a3ae07032ca44e070320a4ee070318a58e07030ca62e070304a6ae0702fca72e0702f4a7ae0702eca82e0702e8a88e0702e4a90e0702e4a96e0702e0a9ce0702e0aa0e0702e4aa6e0702e4aace0702e8ab0e0702ecab4e0702f0ab8e0702f4abce0702f8abee070300ac0e070308ac2e070310ac4e070318ac6e070324ac8e07032cac8e070334ac8e070340ac8e070348ac8e070350ac8e07035cac8e070368ac6e070370ac4e01b0b8c6c0e71af3ac6baf01adbd46b2fa1ab4006a7061a8430699131a3c6c67f27175b81c0d1278b81c0c927b381c0c327d381c0bf27eb81c0bb280381c0b8282381c0b6283b81c0b4285381c0b3286b81c0b1288381c0b0289b81c0b028b381c0af28cb81c0af28e381c0af28fb81c0b0291381c0b0293381c0b1296381c0b1299b81c0b229e381c0b22a2381c0b32a6381c0b32a9381c0b32ac381c0b32aeb81c0b42b0381c0b42b2381c0b42b3b81c0b52b5b81c0b52b7381c0b52b8b81c0b52ba381c0b52bb381c0b42bcb81c0b42be381c0b42bf381c0b52c0381c0b52c1381c0b52c2381c0b62c3381c0b62c4381c0b72c5381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13585 :=
  Segment.checked (readColumns 128 0x20ae0700d0a04e070229143337fb81c089448c8df8e070225123137bb81c0b45a221102f479381c0ca652d16887438b95d4e070371a42e36b0b45c02c173b81c02c276381c02c278b81c02c27b381c02c27d381c02c27eb81c02c280b81c02d282381c02d283b81c02e285381c02f286b81c030288381c031289b81c03228ab81c03428c381c03528d381c03728e381c03828f381c03a290b81c03c291381c03f292381c041293381c043294381c046294381c048294381c04b293381c04e292b81c052291b81c055290b81c05928f381c05c28e381c06028cb81c06428bb81c06828a381c06d288b81c071287b81c076286381c07b284b81c080283b81c085282381c08a281381c08f280381c09527eb81c09b27db81c0a127c381c0a727b381c0ae2a1cb5e6e0702d8e8d2577b81c0bf3a4475d4e070328e93151a543c6930b1a4c1c691031a43fc68efc1a33e868cf71a2bd4688f31a1bc8684f01a03bc67eee19f3b467aec19dbac674ea19c3a466ee919aba0666e8198ba0660e81973a0658e8194ba064ee81923a0642e918fba4638ea18cba862cec1893b861cf21843e190b8268acc5b0b216eac85c0b21702d05c0b61702e05c4e0702ec9c4e0702f89c6e0703089c6e0703189c6e07032c9c6e0703449c0dc1000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨72,80,316,336,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 12666 :=
  Segment.checked (readColumns 128 0x703405c6e07032c9cae07031c9cce07030c9cee0703009d0e0702f49d0e0702ec9d0e0702e09d0e0702d89d0e0702d09cee0702c89cee0702c49cce0702bc9cae0702b89c8e0702b09c6e0702ac9c0aa1702a45bca816da9c5b0a716a29c59ca716329c578a815a2a441e6e07036c9fce070360a0ee070350a1ee070344a2ae070338a36e07032ca42e070320a4ce070314a56e070308a60e0702fca68e0702f4a70e0702eca78e0702e4a80e0702dca88e0702d8a8ee0702d8a94e0702d4a9ae0702d4aa0e0702d4aa6e0702d4aaae0702d8ab0e0702d8ab4e0702e0ab8e0702e4abce0702e8ac0e0702f0ac2e0702f8ac4e070300ac6e070308ac8e070310acae07031cacce070324acce07032cacce070338acce070340acce07034cacce070358acae070360acae07036cac8e070378ac6e11b0b946c0ea1af3bc6b8f51ad3ec6b1011aac206a5101a745c69121174b81c0d2277381c0ca279381c0c527ab81c0c027bb81c0bd27d381c0ba27e381c0b827fb81c0b5280b81c0b4281b81c0b2282b81c0b1284381c0b0285381c0af286381c0af287381c0af288381c0b0289381c0b028a381c0b128bb81c0b228cb81c0b328db81c0b428fb81c0b5292381c0b6297381c0b72a144622e0702e0e9b168b381c0b93a9c6632e0702e4eb11c8e381c0ba3ae381c0bb2b048240e0702ecec92291381c0bb3b449248e0702f0ed72592b81c0bc3b749e4ee0702f0ee32894381c0bc3ba4aa54e0702f0eef2b95b81c0bc3bccb258e0702f0ef92e97381c0bc3bf381c0bc2c0381c0bc2c1381c0bd2c2381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13568 :=
  Segment.checked (readColumns 128 0x80b81c08d468e8dfee0702351a3937e381c08c460dcdf2e07022d163637ab81c0b65b22d1635478381c0cb65ad56a8a450d15d2e070375a43336b0c85c031173381c031275b81c030278381c03027a381c03027bb81c03027db81c03027f381c031280b81c031282381c032283b81c033285381c034286381c035287381c036288b81c037289b81c03928ab81c03a28bb81c03c28cb81c03e28d381c04028e381c04228f381c04428fb81c046290381c049290b81c04b291381c04e291381c051290b81c054290b81c05828fb81c05b28e381c05f28d381c06328c381c06728ab81c06b289381c06f288381c074286b81c078285381c07d284381c082282b81c087281b81c08d280381c09227eb81c09827db81c09d27c381c0a427b381c0aa279b81c0b12a04d5e0e0702e0e8d2a76b81c0c13a4c85d0e070330e97181a64446990c1a6418697011a5bf0696f81a53d4692f21a4bbc690ed1a3ba868ce91a2b9c688e51a1b90684e21a0b8467ee019f380678e019db81c0de29cb81c0de29c381c0de29b381c0dd29a381c0dd299381c0dd298381c0dd296b81c0dd295b81c0de294381c0de293381c0de291b80640e018eb80636e018c38062ae0188b8461ce41853a4608ef1068b085c0dd6d3049c0c21703105c4e07031c9c6e07032c9c6e07033c9c6e0703509c0dd1000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨72,80,256,336,81920,98304⟩ := (cutB 296 (cutF 90112 (cutB 276 (cutF 86016 b0_ok b1_ok) b2_ok) (cutB 276 (cutF 94208 b3_ok (cutA 76 b4_ok b5_ok)) (cutF 94208 b6_ok b7_ok))) (cutF 90112 (cutB 316 b8_ok b9_ok) (cutB 316 (cutF 94208 b10_ok b11_ok) b12_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
