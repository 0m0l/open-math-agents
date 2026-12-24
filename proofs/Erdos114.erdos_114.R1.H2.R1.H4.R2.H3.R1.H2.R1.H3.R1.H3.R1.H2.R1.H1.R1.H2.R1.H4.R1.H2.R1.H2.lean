import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
def b0 : Box := ⟨112,120,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14173 :=
  Segment.checked (readColumns 128 0x238e0702c8a38e0702c0a36e0702b8a34e0702aca32e0702a4a32e07029ca30e070294a2ee07028ca2ce070284a2ae07027ca26e070274a24e070270a20e070268a1ee070264a1ae070260a16e07025ca12e070258a0ee070254a08e070254a04e0702509fee0702509fae07024c9f4e07024c9eee07024c9e8e07024c9e2e0702509dce0702509d6e0702509d0e0702549cae0702549c4e0702589be9716da605aa9916726c58a9c15f278564a4179b81c0db27eb81c0d8282381c0d6285b81c0d3288b81c0d228bb81c0d028e381c0ce290381c0cd292b81c0cc294b81c0cb296b81c0cb298381c0ca29a381c0ca29bb81c0ca29d381c0ca29eb81c0cb29fb81c0cb2a1381c0cc2a2381c0cd2a3381c0cd2a4381c0ce2a5381c0d02a6381c0d12a6b81c0d22a7381c0d32a7b81c0d52a8381c0d62a8381c0d72a8381c0d92a8381c0da2a8381c0dc2a7b81c0de2a738069ae21a639c694ec1a43c468cf61a1bf1429829fc11529129cc355a8c2984655e89258a1856484159a08564801591f85627d1579f055a7a1551e85dae070361467a37a381c0d44e9ecdf4e0703452e7c37fb81c0cf489f4e06e0703351481384381c0cb286381c0c9288381c0c728ab81c0c528cb81c0c228eb81c0c0291381c0be293381c0bb295b81c0b8298381c0b529ab81c0b229d381c0ae29f381c0ab2a1b81c0a72a4381c0a32a6381c09f2a8381c09a2aab81c0962acb81c0932ae381c0902b0381c0902b1b81c0902b3381c0902b4b81c0902b6381c0912b7b81c0922b9381c0932ba381c0942bbb81c0962bcb81c0972bdb81c0992beb81c09b2bfb81c09d2c0b81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13422 :=
  Segment.checked (readColumns 128 0x23ce0700f4a34e0700f0a2ee0700e8a28e0700e4a20e0700dca16e07022d1636383b81c08b458d4e04e070229143437e381c0b55aa29143447ab81c0cb65ad56a8a450cd5d8e070371a23236a8c85c032174381c032277381c032279b81c03227c381c03227e381c033280381c034282381c034283b81c035285381c036286b81c038287b81c039288b81c03a289b81c03c28ab81c03e28bb81c03f28c381c04128cb81c04328d381c04528d381c04828db81c04a28db81c04c28d381c04f28d381c05228cb81c05428c381c05728b381c05b28a381c05e288b81c062287b81c065286b81c069285381c06d284381c071283381c076282381c07a281381c07e280381c08327f381c08827eb81c08d27db81c09227d381c09727cb81c09c27bb81c0a127b381c0a627ab81c0ac27a381c0b1279381c0b7278b81c0be277381c0c5275381c0ce2000000000000000000000000064ab45a4a716d28c5c0a1171b81c09f272b81c09e274381c09e275381c09e276b81c09e277b81c09e278b81c09f279381c0a027a381c0a127ab81c0a327b381c0a427bb81c0a627c381c0a927cb81c0ab27c381c0ae27c381c0b127b381c0b527a381c0b9278381c0be276381c0c3287c0dd0e070324e28fc72381c0d038c3d5c0dc28cbb0634e018d381c0db28db81c0d728db81c0d328e381c0cf28e381c0cb28eb81c0c728eb81c0c428eb81c0c128eb81c0be28eb81c0bb28eb81c0b828e381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨112,120,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14026 :=
  Segment.checked (readColumns 128 0x230e0702d4a30e0702c8a2ee0702c0a2ce0702b8a2ae0702aca2ae0702a4a28e07029ca26e070294a24e070290a22e070288a1ee070280a1ce070278a18e070274a16e070270a12e07026ca0ee070268a0ae070264a06e070260a00e0702609fce07025c9f6e07025c9f2e07025c9ece07025c9e6e07025c9e0e07025c9dae0702609d6e0702609d0e0702649cae0702649c4e0702689bc9b16d2705aa9e167a7c58ea115f290568a91079b81c0db27eb81c0d8282b81c0d5286381c0d3289381c0d228c381c0d028eb81c0cf291381c0ce293381c0cd295381c0cc297381c0cc299381c0cb29ab81c0cb29cb81c0cb29e381c0cb29fb81c0cc2a0b81c0cc2a2381c0cd2a3381c0ce2a4381c0cf2a5b81c0cf2a6381c0d02a7381c0d22a8381c0d32a8b81c0d42a9381c0d52a9b81c0d72a9b81c0d82a9b81c0d92a9b81c0db2a9b81c0dc2a9381c0de2a8b806a0e31a7ba069aed1a63c8692f751250a8cfd54238a850456228a7b0c5721ca6d1758214962821592005647e1589f45607c1579e855a791559e054e78176b81c0d7509e0deae07034d367937db81c0d04a1ece00e0703351c7d382381c0cb284b81c0c9286b81c0c7288b81c0c528b381c0c328d381c0c128f381c0bf291b81c0bc293b81c0ba296381c0b7298b81c0b529b381c0b229db81c0af2a0381c0ac2a2b81c0a82a4b81c0a52a7381c0a12a9381c09e2abb81c09a2adb81c0972afb81c0942b1381c0932b3381c0932b4b81c0922b6381c0932b7b81c0932b8b81c0942ba381c0942bbb81c0952bcb81c0972bdb81c0982bf381c09a2c0381c09c2c1381c09e2c2381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13406 :=
  Segment.checked (readColumns 128 0x23ae0700e8a34e0700e4a2ee0700dca28e0700d8a20e0700d4a16e0702291433383b81c089448c8e04e070225123237e381c0b55aa25123147ab81c0ca652d16888440c15d8e070371a02f36a8bc5c02f173b81c02f276b81c02f279b81c02f27bb81c02f27db81c03027fb81c031281b81c031283381c032284b81c033286381c035287381c036288381c037289381c03928a381c03b28ab81c03c28b381c03e28bb81c04028c381c04228c381c04528c381c04728c381c04a28c381c04c28bb81c04f28b381c05228ab81c055289b81c058288b81c05c287b81c05f286b81c063285b81c067284b81c06b283b81c06f282b81c073282381c078281381c07c280381c08127fb81c08627f381c08b27e381c09027db81c09527d381c09a27cb81c09f27c381c0a527bb81c0aa27ab81c0b027a381c0b6279381c0bd277b81c0c4275b81c0cd20000000000000000000000000622bc59ea716ba8c5baa117027c5c8e0702789cee0702749d2e0702749d6e0702749dae0702749dee0702789e2e07027c9e6e0702809e8e0702889eae0702909ece0702989eee0702a09eee0702ac9eee0702b49ece0702c49e8e0702d09e4e0702e09dee0702f49d6e0703089cee070320a1eff71b81c0d038a3d9c0dc28b3b462ce218bb81c0dc28bb81c0d828c381c0d428c381c0d028cb81c0cc28cb81c0c928cb81c0c628cb81c0c328cb81c0c028cb81c0bd28cb81c0ba28cb81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨112,120,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13794 :=
  Segment.checked (readColumns 128 0x8cb81c0b428cb81c0b228c381c0b028c381c0ad28bb81c0ab28b381c0a928ab81c0a628ab81c0a428a381c0a2289b81c0a0289381c09f288b81c09d287b81c09b287381c09a286381c098285381c097284b81c096283b81c095282b81c094281b81c093280381c09327f381c09227db81c09227c381c09227b381c092279b81c092278381c092276b81c092275381c092273b81c092272381c0932702505ba9416c2545a29616425c5829815c26c5e6e07036c9fae070360a0ae070354a18e07034ca24e070340a30e070338a3ae070334a42e07032ca4ce070328a54e070320a5ce07031ca64e07031ca6ae070318a72e070318a78e070318a7ee070318a82e070318a88e07031ca8ce07031ca92e070320a96e070324a9ae070328a9ee07032caa0e070330aa4e070338aa6e07033caa8e070344aa8e070348aa8e070350aaae070358aa8e070360aa8e070364aa8e07036caa6e070374aa4e01a8b886a0e71a73ac698f01a4bd868cfc1a1c0867d0a19bc5040001309414d23c52a90176381c0d7279b81c0d227c381c0d027eb81c0cd280b81c0cb282b81c0ca284b81c0c8286b81c0c6288b81c0c528ab81c0c328cb81c0c128eb81c0bf291381c0bd293381c0bb295b81c0b8298381c0b629ab81c0b329d381c0b129fb81c0ae2a2381c0ab2a4b81c0a82a6b81c0a42a9381c0a12ab381c09d2ad381c09a2af381c0992b0b81c0982b2381c0972b3b81c0972b5381c0972b6b81c0972b8381c0972b9381c0982bab81c0992bbb81c09a2bcb81c09c2be381c09e2bf381c09f2c0381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13082 :=
  Segment.checked (readColumns 128 0x8e381c03f28cb81c03d28b381c03b289381c03a287b81c039285b81c08c460dce0ce07022d1636380b81c08b458d4df6e0702d56a8a450d11eae07032d96b55aa291434576381c0dc688ccdaa331700c85cee0700c89dae0700c89e6e0700c89f0e0700c89f8e0700cca00e0700cca08e0700d0a10e0700d4a16e0700d8a1ce0700dca20e0700e0a26e0700e8a2ae0700eca2ee0700f4a32e0700f8a34e070100a38e070108a3ae070110a3ce07011ca3ce070124a3ee07012ca3ee070138a3ee070140a3ce07014ca3ae070158a36e070164a32e070174a2ee070180a28e070190a24e0701a0a1ee0701b0a18e0701c0a14e0701d0a10e0701e0a0ae0701f4a06e070204a02e0702189fee07022c9fae0702409f6e0702549f4e0702689f0e07027c9ece0702909eae0702a89e6e0702c09e4e0702d89e0e0702f49dae0703109d2e070334800000000000000000000000000180b9167ab85aea916f29c5c4e0702949c8e0702909cce07028c9d0e07028c9d4e07028c9d8e0702909dce0702949dee0702989e0e07029c9e2e0702a49e4e0702ac9e4e0702b89e4e0702c09e4e0702cc9e2e0702dc9dee0702e89dae0702fc9d4e0703109cee070324a150171b81c0d0388bd9c0dc289bb4628e218ab81c0dd28b381c0d828b381c0d428bb81c0d028bb81c0cd28c381c0c928c381c0c628cb81c0c328cb81c0c028cb81c0bd28cb81c0ba28cb81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨112,120,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13632 :=
  Segment.checked (readColumns 128 0x8ab81c0b728a381c0b428a381c0b2289b81c0b0289b81c0ad289381c0ab288b81c0a9288b81c0a7288381c0a5287b81c0a3287381c0a1286b81c0a0285b81c09e285381c09d284381c09c283381c09a282b81c099281b81c098280b81c09727fb81c09727e381c09627d381c09627bb81c09627ab81c095279381c095277b81c095276381c096274b81c096273381c096272381c0972702605ba9816c2645a69a165a705869d15da7c55ca6179b81c0db27f381c0d8283381c0d5286b81c0d3289b81c0d128cb81c0cf28f381c0cd291b81c0cc293b81c0ca296381c0c9298381c0c9299b81c0c829bb81c0c829d381c0c729f381c0c72a0b81c0c72a1b81c0c82a3381c0c82a4b81c0c92a5b81c0c92a6b81c0ca2a7b81c0cb2a8b81c0cc2a9b81c0cd2aa381c0cf2aab81c0d02ab381c0d22abb81c0d32abb81c0d52abb81c0d62abb81c0d82abb81c0da2ab381c0dc2ab381c0de2aab806a8e31a93a06a2ed1a7bc8698f71a4bf468d031a142867714197c8c4001328e14ca2c5268d176b81c0d627a381c0d127cb81c0ce27f381c0cc281381c0ca283381c0c8285381c0c6287381c0c5289381c0c328b381c0c128d381c0bf28f381c0be291b81c0bc294381c0b9296381c0b7299381c0b529bb81c0b329e381c0b02a0b81c0ae2a3381c0ab2a5381c0a82a7b81c0a52aa381c0a32ac381c0a02ae381c09d2b0381c09b2b1b81c09a2b3381c0992b5381c0992b6b81c0982b7b81c0982b9381c0992bab81c0992bbb81c09a2bd381c09b2be381c09d2bf381c09e2c0381c0a02c1381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13076 :=
  Segment.checked (readColumns 128 0x238e0700f0a32e0700e8a2ce0700e4a24e0700dca1ee0700d8a16e0702291434383381c08a450cce02e070225123237db81c0b55aa25123247ab81c0cb65ad56a89448c55d8e070371a03036a0c05c02f173b81c02f276b81c02f279381c02f27bb81c03027e381c030280381c030282381c031283b81c032285381c033286b81c034287b81c035289381c03728a381c03828b381c03a28bb81c03c28cb81c03d28d381c03f28db81c04228e381c04428e381c04628e381c04928e381c04b28e381c04e28db81c05128d381c05428c381c05728b381c05a28a381c05e289381c061287b81c065286b81c069285b81c06d284b81c072283b81c076282b81c07a281b81c07f280b81c08427fb81c08927f381c08e27e381c09327db81c09827cb81c09d27c381c0a327b381c0a927ab81c0af279b81c0b5278b81c0bc277381c0c3275381c0cd20000000000000000000000000000662b85aaa916e2985c0a4171b81c0a3272b81c0a2274381c0a2274b81c0a2275b81c0a3276b81c0a4277381c0a5277b81c0a7278381c0a8278b81c0aa278b81c0ad278b81c0af278b81c0b3278381c0b6277381c0ba276381c0be274b81c0c3273381c0c9271b81c0d02863e5c0dc2883bc620e4188b81c0de289381c0da289381c0d6289b81c0d228a381c0cf28a381c0cb28ab81c0c828ab81c0c528ab81c0c228ab81c0bf28ab81c0bc28ab81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨120,128,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14166 :=
  Segment.checked (readColumns 128 0x8db81c0b428db81c0b228d381c0af28d381c0ad28cb81c0aa28c381c0a828c381c0a628bb81c0a428b381c0a228ab81c0a028a381c09e289381c09c288b81c09b288381c099287381c098286381c097285381c096284381c095283381c094282381c093280b81c09327fb81c09227e381c09227cb81c09227bb81c09227a381c092278b81c092277381c092275b81c093274381c093272b81c094271381c09526f2545b49616a25c59a9916226857a9c172b8160a227ab81c0da27f381c0d7283381c0d5286b81c0d3289b81c0d128c381c0cf28eb81c0ce291381c0cc293381c0cb295381c0ca297381c0ca299381c0c929ab81c0c929c381c0c929db81c0c929f381c0c92a0b81c0ca2a1b81c0ca2a3381c0cb2a4381c0cc2a5381c0cd2a6381c0ce2a7381c0cf2a7b81c0d02a8b81c0d22a8b81c0d32a9381c0d52a9381c0d62a9b81c0d82a9b81c0d92a9381c0db2a9381c0dc2a8b81c0de2a838069ee41a73a4698ed1a53c868ef81a23f93e982a04194e9029d43d568c29846d5a88257a185608315820455e801571f855a7d1561ec54e7b177381c0d7509ecdeae07034d367c37d381c0d04a9f4dfee0703391e80381b81c0cc283b81c0ca286381c0c8288381c0c628a381c0c428c381c0c228e381c0c0290b81c0bd292b81c0bb295381c0b8297b81c0b529a381c0b229cb81c0ae29eb81c0ab2a1381c0a72a3b81c0a32a5b81c09f2a8381c09b2aa381c0972ac381c0932ae381c0912afb81c0902b1b81c0902b3381c0902b4b81c0912b6381c0912b7381c0922b8b81c0932ba381c0952bb381c0962bc381c0982bdb81c0992beb81c09b2bfb81c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13368 :=
  Segment.checked (readColumns 128 0x240e0700fca3ae0700f8a34e0700f0a2ee0700eca26e0700e4a1ee0700e0a16e0702311837383381c08b458d8e02e07022d163537db81c0b55aa291434479b81c0cb65ad56a8a450cd5d4e070379a03336b0c85c4e0700c89d0e0700c89dce0700c89e6e0700c89f0e0700cc9f8e0700cca00e0700d0a08e0700d4a0ee0700d8a14e0700dca1ae0700e0a1ee0700e4a24e0700eca28e0700f0a2ae0700f8a2ee0700fca30e070104a32e07010ca34e070118a36e070120a36e070128a36e070134a36e07013ca36e070148a34e070154a32e070160a2ce07016ca28e070178a24e070188a1ee070198a1ae0701a4a16e0701b4a10e0701c8a0ce0701d8a08e0701e8a04e0701fca00e07020c9fce0702209fae0702349f6e0702489f4e07025c9f0e0702709eee0702849ece07029c9eae0702b09e6e0702c89e4e0702e09e0e0702fc9dae0703189d2e07034080000000000000000000000000196af16a2a45b6a61702905c6e0702889cce0702849d2e0702849d6e0702849dae0702849dee0702849e2e0702889e4e07028c9e8e0702949eae07029c9ece0702a09eee0702ac9eee0702b49eee0702c09eee0702cc9eae0702dc9e6e0702ec9dee0702fc9d6e070310a1d0073b81c0ca389be9c6e070348e2ef218c3a8632e018cb81c0da28d381c0d528d381c0d128db81c0cd28db81c0ca28db81c0c628e381c0c328e381c0c028e381c0bd28e381c0ba28e381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨120,128,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14017 :=
  Segment.checked (readColumns 128 0x230e0702d8a2ee0702d0a2ce0702c4a2ce0702bca2ae0702b4a28e0702a8a28e0702a0a26e070298a24e070290a22e07028ca20e070284a1ce07027ca1ae070274a18e070270a14e07026ca10e070268a0ce070264a08e070260a04e07025ca00e0702589fae0702589f6e0702589f0e0702589eae0702549e6e0702589e0e0702589dae0702589d4e0702589cee07025c9c8e0702609c09816f2645b49a16aa7059c9d16327c57aa215a2985cce017b381c0da27fb81c0d7283b81c0d5287381c0d328a381c0d128cb81c0cf28f381c0ce291b81c0cd294381c0cc296381c0cb298381c0cb299b81c0ca29bb81c0ca29d381c0ca29eb81c0ca2a0381c0cb2a1b81c0cb2a3381c0cc2a4381c0cc2a5381c0cd2a6381c0ce2a7381c0cf2a8381c0d02a9381c0d12a9b81c0d32aa381c0d42aab81c0d52aab81c0d72aab81c0d82aab81c0da2aab81c0db2aab81c0dd2aa3806a6e11a93946a2e91a7bb869af31a53e540932a3bfd4c8d2a1c19548929f439588629bc655c84257a0855e801579f855c7d1569ec5567a1549e454a79177b81c0d64f9e4dece070349327a37db81c0cf491f0e00e0703351480382381c0cb284b81c0c9286b81c0c7288b81c0c528ab81c0c328cb81c0c128eb81c0bf291381c0bc293381c0ba295b81c0b7298381c0b429ab81c0b129d381c0ae29fb81c0ab2a2381c0a82a4381c0a52a6b81c0a12a9381c09e2ab381c09a2ad381c0972af381c0942b1381c0932b2b81c0932b4381c0932b5b81c0932b7381c0932b8b81c0942b9b81c0952bb381c0962bcb81c0972bdb81c0982beb81c09a2bfb81c09c2c0b81c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13371 :=
  Segment.checked (readColumns 128 0x90381c03d28eb81c03b28d381c03928b381c038289b81c036287b81c08b458d4e16e0702291434383381c08a450cce02e070225123237db81c0b55aa25123147a381c0d56ab2994b45a2211030675381c0de680c0dac2f171381c02f274381c02f277381c02f279b81c02f27c381c03027e381c030280381c031281b81c032283381c033284b81c034286381c035287381c036288381c038289381c03928a381c03b28ab81c03d28bb81c03f28c381c04128c381c04328cb81c04528cb81c04728cb81c04a28c381c04c28c381c04f28bb81c05228b381c05528a381c058289381c05c287b81c05f286b81c063285b81c067284b81c06b283b81c06f282b81c073282381c078281381c07c280381c08127fb81c08627eb81c08b27e381c09027db81c09527d381c09a27c381c0a027bb81c0a527b381c0ab27ab81c0b1279b81c0b7278b81c0be277381c0c5274b81c0cf200000000000000000000000000632c45a2aa16c2985bea3171381c0a2272b81c0a1273b81c0a0275381c0a0276381c0a0277381c0a1278381c0a2278b81c0a3279b81c0a427a381c0a627ab81c0a827ab81c0aa27b381c0ac27b381c0af27ab81c0b3279b81c0b6278b81c0ba277381c0bf275381c0c4273b81c0ca287bf1c6e070348e26f418abac62ae018b381c0db28b381c0d728bb81c0d328bb81c0cf28bb81c0cb28c381c0c828c381c0c528c381c0c128c381c0be28c381c0bc28c381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨120,128,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13846 :=
  Segment.checked (readColumns 128 0x8c381c0b628c381c0b428bb81c0b128bb81c0af28b381c0ac28b381c0aa28ab81c0a828a381c0a628a381c0a3289b81c0a1289381c0a0288b81c09e288381c09c287381c09a286b81c099285b81c098284b81c096284381c095283381c094282381c093281381c092280381c09127eb81c09127d381c09127c381c09027ab81c090279381c090277b81c090276381c090274b81c091273381c091271b81c0922702485b89316b25059e94163a5458097172b816c9a27ab81c0da27fb81c0d7283b81c0d4287381c0d228a381c0d028cb81c0ce28f381c0cc291b81c0ca293b81c0c9296381c0c7298381c0c6299b81c0c529bb81c0c529d381c0c529eb81c0c42a0381c0c52a1b81c0c52a3381c0c52a4381c0c62a5b81c0c72a6b81c0c82a7b81c0c92a8b81c0ca2a9381c0cb2aa381c0cc2aab81c0ce2ab381c0cf2ab381c0d12ab381c0d32abb81c0d52abb81c0d62ab381c0d82ab381c0da2ab381c0dc2aab81c0de2aa3806a4e41a8ba069eed1a6bc8694f81a3bf86890419fc3067116100000077381c0d627a381c0d127cb81c0cf27eb81c0cd280b81c0cb282b81c0c9284381c0c8286381c0c6288381c0c428a381c0c328c381c0c128e381c0bf290381c0bd292b81c0bb295381c0b8297b81c0b629a381c0b329cb81c0b129f381c0ae2a1b81c0ab2a4381c0a82a6381c0a42a8b81c0a12aab81c09e2acb81c09b2aeb81c0992b0381c0982b1b81c0972b3381c0972b4b81c0972b6381c0972b7b81c0982b9381c0982ba381c0992bbb81c09b2bcb81c09c2bdb81c09e2beb81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13038 :=
  Segment.checked (readColumns 128 0x23ce070104a36e0700fca30e0700f8a2ae0700f0a24e0700e8a1ce0700e4a14e0702311838382b81c08c460dce00e07022d163637d381c0b65b22d1635479b81c0d66b32d96b55aa291434675381c0de680d0dac33171381c033274381c033277381c033279b81c03327c381c03327e381c033280381c034282381c034284381c035285b81c036287381c037288b81c039289b81c03a28ab81c03b28bb81c03d28cb81c03f28db81c04128e381c04328eb81c04528f381c04728fb81c04928fb81c04c28fb81c04e28fb81c05128fb81c05328f381c05628e381c05a28d381c05d28bb81c06128ab81c064289381c068287b81c06c286b81c070285381c074284381c078282b81c07d281b81c081280b81c08627fb81c08b27eb81c09027db81c09527cb81c09a27c381c09f27b381c0a527a381c0ab279b81c0b1278b81c0b7277b81c0be276381c0c6274381c0d020000000000000000000000000000612f05a2b016cab05bea9171381c0a8272b81c0a7273b81c0a6274b81c0a6275b81c0a7276381c0a7277381c0a8277b81c0aa278381c0ab278b81c0ad278b81c0b0278b81c0b2278b81c0b5278381c0b8277381c0bc276381c0c0274b81c0c5273381c0cb2853f9c4e07034ce20f41893ac626e0189b81c0db28a381c0d728ab81c0d328b381c0cf28b381c0cc28bb81c0c828bb81c0c528c381c0c228c381c0bf28c381c0bc28c381c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨120,128,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13665 :=
  Segment.checked (readColumns 128 0x8a381c0b828a381c0b6289b81c0b3289b81c0b1289381c0af289381c0ac288b81c0aa288381c0a8287b81c0a6287b81c0a4287381c0a2286b81c0a0286381c09f285381c09d284b81c09c283b81c09b282b81c099282381c098281381c097280381c09627f381c09527e381c09527cb81c09427bb81c09427a381c094278b81c094277381c094276381c094274b81c095273381c095271b81c0952702585b89716ba605a2991652685829b15d2745cce055a989ece070368a00e07035ca10e070350a1ee070348a2ae070340a34e070338a40e070330a48e07032ca52e070328a5ae070320a62e070320a6ae07031ca72e070318a78e070318a7ee070318a84e070318a8ae070318a90e07031ca94e07031ca9ae070320a9ee070324aa2e070328aa6e07032caaae070330aace070334aaee07033cab0e070340ab2e070348ab2e070350ab2e070354ab2e07035cab2e070364ab2e07036cab0e070370aaee070378aace11aab946a8ea1a93bc6a0f41a6be4694ff1a3c146850d19e4586592810000077381c0d527ab81c0d027d381c0ce27f381c0cb281381c0c9283381c0c8285381c0c6286b81c0c4288b81c0c328ab81c0c128cb81c0bf28eb81c0bd290b81c0bb293381c0b9295b81c0b7298381c0b529ab81c0b229d381c0b029fb81c0ae2a2381c0ab2a4b81c0a82a7381c0a52a9b81c0a32abb81c0a02adb81c09d2afb81c09b2b1b81c09a2b3381c0992b4b81c0992b6381c0992b7b81c0992b9381c0992ba381c09a2bbb81c09a2bcb81c09c2bdb81c09d2bf381c09e2c0381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13037 :=
  Segment.checked (readColumns 128 0x23ce0700f8a36e0700f0a30e0700eca2ae0700e4a24e0700e0a1ce07022d1636385381c08b458d4e0ae0702291434380381c0b55aa29143347d381c0b55aa251232479b81c0d66b32d96b55aa251231675381c0de678c4dac301700c05d0e0700c09dae0700c09e4e0700c09eee0700c09f8e0700c0a00e0700c4a08e0700c4a0ee0700c8a14e0700cca1ae0700d0a20e0700d8a24e0700dca28e0700e4a2ce0700e8a30e0700f0a32e0700f8a34e070100a36e070108a38e070110a38e070118a3ae070124a3ae07012ca38e070138a38e070144a36e070150a32e07015ca2ce07016ca28e070178a24e070188a20e070198a1ae0701a4a16e0701b8a12e0701c8a0ee0701d8a0ae0701eca06e0701fca02e0702109fee0702249fae0702389f8e07024c9f4e0702649f2e0702789eee0702909ece0702a49e8e0702bc9e4e0702d89e0e0702f49dce0703149d2e07033c8000000000000000000000000000019cb016bab05baa917029c5c8e0702989cce0702949d0e0702949d4e0702989d6e07029c9dae0702a09dce0702a49dee0702ac9e0e0702b09e0e0702bc9e0e0702c49e0e0702d09dee0702e09dae0702f09d6e0703009d2e0703149cce07032c9c4e070348a18f61873b461ee1188381c0dd288381c0d8288b81c0d5289381c0d1289381c0cd289b81c0ca289b81c0c728a381c0c428a381c0c128a381c0be28a381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨112,120,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13879 :=
  Segment.checked (readColumns 128 0x8a381c0b728a381c0b5289b81c0b2289381c0b0288b81c0ae288381c0ac287b81c0aa287381c0a8286b81c0a6286381c0a5285b81c0a3285381c0a2284381c0a0283b81c09f282b81c09e281b81c09d280b81c09d27f381c09c27e381c09b27d381c09b27bb81c09b27a381c09b279381c09b277b81c09b276381c09c274b81c09c273381c09d272381c09d2702785ba9f16ca845aaa2167a90590a715eab04001e6e0703689fce07035ca0ce070354a1ae07034ca26e070344a32e070340a3ce07033ca46e070338a50e070334a58e070334a60e070330a68e070330a6ee070330a74e070330a7ce070330a82e070334a86e070334a8ce070338a90e07033ca96e07033ca9ae070340a9ee070344aa0e070348aa4e07034caa6e070354aa8e070358aaae07035caaae070360aace070368aace07036caaae070374aaae070378aa8e01a9b906a4e91a83b469ef251a40a98f85422ca94fd55a20a8d0456a14a830c57a08a7715582009627e1589f45627b1581e855c791569e0556771549d854a76177381c0d74f9dcdece070349307837e381c0ce489e4e02e070331127d382b81c0ca285381c0c8287381c0c6289b81c0c428bb81c0c228db81c0c0290381c0bd292381c0bb294b81c0b9297381c0b6299381c0b429c381c0b129e381c0ae2a0b81c0ac2a3381c0a92a5b81c0a62a8381c0a32aa381c0a02acb81c09d2aeb81c09a2b0b81c0972b2381c0962b4381c0952b5b81c0952b7381c0952b8b81c0952ba381c0952bb381c0962bcb81c0972be381c0982bf381c0992c0381c09a2c1381c09c2c2381c09e2c3381c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13404 :=
  Segment.checked (readColumns 128 0x8eb81c03828d381c03628bb81c035289b81c033288381c032286381c089448c4e0ee0702211030381381c088440bcdf8e0702d16887438b91eae07032994b45a21d0e2d576381c0dc678b4da82c1700b05cee0700b09dae0700b09e4e0700b09eee0700b49f6e0700b49fee0700b8a04e0700bca0ae0700bca10e0700c4a16e0700c8a1ae0700cca1ee0700d4a22e0700d8a24e0700e0a28e0700e8a2ae0700eca2ae0700f8a2ce070100a2ce070108a2ce070110a2ce07011ca2ae070128a2ae070130a28e07013ca26e070148a22e070158a1ee070164a1ae070174a18e070184a14e070190a10e0701a0a0ce0701b4a0ae0701c4a06e0701d8a04e0701e8a02e0701fca00e0702109fce0702249fae0702389f8e07024c9f6e0702609f4e0702789f2e07028c9f0e0702a49eee0702bc9ece0702d49e8e0702f09e2e07030c9d8e070330800000000000000000000000017eb116629c5a8a316da805c09e171b81c09d273381c09c274381c09c275381c09c276381c09d277381c09d278381c09e278b81c09f279b81c0a127a381c0a327ab81c0a527ab81c0a727ab81c0aa27ab81c0ad27a381c0b0279b81c0b4278b81c0b8277381c0bc275381c0c2273b81c0c8271b81c0cf2883e1c0dc2893bc626e4189b81c0dd28a381c0d928a381c0d528a381c0d228ab81c0ce28ab81c0cb28ab81c0c728ab81c0c428ab81c0c128ab81c0bf28ab81c0bc28ab81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨112,120,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13762 :=
  Segment.checked (readColumns 128 0x220e0702e4a1ee0702dca1ee0702d4a1ce0702cca1ae0702c4a18e0702bca16e0702b4a14e0702aca12e0702a8a10e0702a0a0ee070298a0ae070294a08e070290a04e07028ca00e0702889fce0702849f8e0702809f4e0702809eee07027c9eae07027c9e4e07027c9e0e07027c9dae0702809d4e0702809cee0702809cae0702849c4e0702889bea316da905aea61692a059aab162abc400001e8e0703689fee07035ca0ee070350a1ce07034ca28e070344a34e070340a3ee07033ca48e070338a52e070338a5ae070334a62e070334a6ae070334a72e070334a78e070334a80e070334a86e070338a8ae070338a90e07033ca96e070340a9ae070340a9ee070344aa2e070348aa6e07034caa8e070350aace070354aaee070358ab0e070360ab0e070364ab0e070368ab0e070370ab0e070374ab0e01abb846ace51aaba93c922a9bb9488c2a93cd50882a83e156852a6bf95a822a4c115e802a2c31607e2a0455607d29b489607b2581e4560781571dc55a761559d4552751539d054674177381c0d64e1d4dece0703452c7637eb81c0cd471e4e04e07032d087e383b81c0c8285b81c0c6287b81c0c428a381c0c228c381c0c028e381c0be290b81c0bc292b81c0ba295381c0b7297b81c0b529a381c0b329cb81c0b029f381c0ae2a1b81c0ab2a4381c0a92a6b81c0a62a8b81c0a42ab381c0a12adb81c09e2afb81c09c2b1b81c09a2b3b81c0982b5381c0972b6b81c0972b8381c0962b9b81c0962bb381c0972bcb81c0972be381c0982bf381c0992c0b81c09a2c1b81c09b2c2b81c09d2c3b81c09f2c4b81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13417 :=
  Segment.checked (readColumns 128 0x23ae0700d4a34e0700cca2ee0700c8a26e0700c0a20e070221102f386381c087438b8e0ee07021d0e2d381381c086430b0df8e0702cd6686430ad1eae07032994b359a150a2a576381c0dc678a8da8291700a45cce0700a49d8e0700a49e2e0700a49ece0700a89f4e0700a89fce0700aca02e0700b0a0ae0700b4a0ee0700b8a14e0700bca18e0700c0a1ce0700c8a20e0700cca22e0700d4a24e0700dca26e0700e4a28e0700eca28e0700f4a28e0700fca28e070108a28e070110a26e07011ca26e070128a24e070134a22e070140a1ee07014ca1ce07015ca18e070168a14e070178a12e070188a10e070198a0ce0701a8a0ae0701bca08e0701cca06e0701e0a02e0701f4a00e070208a00e07021c9fee0702309fce0702449fae07025c9f8e0702709f6e0702889f4e0702a09f2e0702b49eee0702d09eae0702e89e4e0703089dae07033080000000000000000000000000192a816928c5b0a016f2785c4e0702749cae0702709cee07026c9d2e07026c9d6e0702709dae0702709dee0702749e0e07027c9e4e0702809e6e0702889e6e0702909e8e0702989e8e0702a49e8e0702b09e6e0702bc9e2e0702cc9dee0702dc9dae0702f09d4e0703049cee07031c9c6e07033ca16fb70370a1ef1187b9c61ee0188381c0db288381c0d7288b81c0d3288b81c0d0288b81c0cc288b81c0c9288b81c0c6288b81c0c4288b81c0c1288b81c0be288b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨112,120,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13452 :=
  Segment.checked (readColumns 128 0x222e0702e4a20e0702dca20e0702d0a1ee0702c8a1ee0702c0a1ce0702b8a1ae0702b0a18e0702a8a16e0702a0a14e070298a12e070290a10e07028ca0ee070284a0ae070280a08e07027ca04e070278a00e0702749fee0702709fae07026c9f6e0702689f0e0702689ece0702689e6e0702649e0e0702649dce0702689d6e0702689d0e0702689cae0702689c6e07026c9c09c16e2745b09e169a7c598a116228c574a61007a381c0da27f381c0d7283b81c0d5287381c0d228a381c0d128d381c0cf28fb81c0ce292381c0cc294b81c0cb296b81c0ca298b81c0ca29ab81c0c929cb81c0c929e381c0c929fb81c0c92a1b81c0c92a2b81c0c92a4381c0c92a5b81c0ca2a6b81c0cb2a7b81c0cb2a8b81c0cc2a9b81c0cd2aab81c0ce2ab381c0d02ac381c0d12ac381c0d22acb81c0d42acb81c0d52ad381c0d72ad381c0d92acb81c0da2acb81c0dc2ac381c0de2ac3806ace51aaba46a8ee1a93cc69ef81a6bf8693041a2c2c67f1419b480412a9114c2305328a14c2205248a176b81c0d627ab81c0d027d381c0cd27fb81c0cb281b81c0c8284381c0c7285b81c0c5287b81c0c3289b81c0c128bb81c0c028e381c0be290381c0bc292381c0ba294b81c0b8297381c0b6299b81c0b429c381c0b229eb81c0af2a1381c0ad2a3b81c0ab2a6381c0a82a8b81c0a62ab381c0a42ad381c0a12af381c09f2b1381c09d2b3381c09c2b4b81c09b2b6381c09a2b7b81c09a2b9381c09a2bab81c09a2bbb81c09b2bd381c09b2be381c09c2bfb81c09d2c0b81c09f2c1b81c0a02c2b81c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13093 :=
  Segment.checked (readColumns 128 0x236e0700e4a32e0700dca2ce0700d8a24e0700d0a1ee0702291433385b81c089448c8e0ce0702251231380b81c088440c0df8e0702d16888440bd1eae07032994b45a21d0e2e576381c0dc678b4da82d1700b05cee0700b09d8e0700b09e4e0700b09ece0700b49f6e0700b49fee0700b4a06e0700b8a0ce0700bca12e0700c0a18e0700c4a1ce0700c8a22e0700d0a26e0700d4a28e0700dca2ce0700e4a2ee0700eca30e0700f4a32e0700fca32e070104a34e07010ca34e070118a32e070120a32e07012ca30e070138a2ee070144a2ae070150a28e070160a24e07016ca20e07017ca1ce07018ca18e07019ca14e0701aca10e0701bca0ce0701d0a0ae0701e0a06e0701f4a02e070208a00e07021c9fce0702309fae0702449f8e0702589f4e0702709f2e0702889f0e07029c9ece0702b49eae0702d09e6e0702ec9e0e0703089d6e0703308000000000000000000000000000194ae169aa45b4a516fa8c5c4e0702889cae0702889cee0702849d2e0702889d4e0702889d8e07028c9dae0702909dce0702989dee07029c9e0e0702a89e0e0702b09e0e0702bc9e0e0702c89dee0702d49dae0702e49d6e0702f89d2e07030c9cce0703249c6e070340a0efc70370a18f118639c61ae0187381c0db287b81c0d7287b81c0d4288381c0d0288381c0cd288b81c0ca288b81c0c7288b81c0c4288b81c0c1288b81c0be288b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨112,120,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13268 :=
  Segment.checked (readColumns 128 0x218e0702f0a18e0702e4a16e0702dca16e0702d4a14e0702cca12e0702c4a12e0702bca10e0702b4a0ee0702aca0ce0702a8a0ae0702a0a08e070298a04e070294a02e0702909fee07028c9fce0702849f8e0702849f4e0702809f0e07027c9ece0702789e8e0702789e2e0702789dce0702789d8e0702789d2e0702789cce07027c9c8e07027c9c0a016f2845b4a216b28c5a2a416629c586aa100007a381c0da27fb81c0d7283b81c0d4287b81c0d228ab81c0d128db81c0cf290381c0ce293381c0cd295381c0cc297b81c0cb299b81c0ca29bb81c0ca29db81c0ca29f381c0ca2a0b81c0ca2a2381c0ca2a3b81c0ca2a5381c0cb2a6b81c0cb2a7b81c0cc2a8b81c0cc2aa381c0cd2aab81c0ce2abb81c0cf2acb81c0d02ad381c0d22adb81c0d32adb81c0d52ae381c0d62ae381c0d82ae381c0d92ae381c0db2ae381c0dd2adb806b4e21acb986b0ea1ab3bc6a8f41a93e46a0ff1a64146910c1a1c506771f14ba345328a14ca1c5308614b21452088177381c0d527b381c0cf27db81c0cc280381c0c9282b81c0c7284b81c0c5286b81c0c3288b81c0c128ab81c0c028cb81c0be28eb81c0bc290b81c0ba293381c0b8295381c0b6297b81c0b429a381c0b229cb81c0b029fb81c0ae2a2381c0ac2a4b81c0aa2a7381c0a82a9b81c0a62ac381c0a42ae381c0a22b0381c0a02b2381c09e2b4381c09d2b5b81c09c2b7381c09c2b8b81c09b2ba381c09b2bbb81c09b2bd381c09c2be381c09c2bfb81c09d2c0b81c09e2c2381c09f2c3381c0a12c4381c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13102 :=
  Segment.checked (readColumns 128 0x236e0700d8a30e0700d4a2ae0700cca24e0700c8a1ee0702211030385b81c088440bce0ce07021d0e2e380b81c0b45a21d0e2d47e381c0b359a190c2c47ab81c0d56ab2994b359a190c2b676381c0dc678a8da82a1700a85cce0700a49d8e0700a49e2e0700a89ece0700a89f4e0700a89fce0700aca04e0700aca0ae0700b0a10e0700b4a16e0700b8a1ae0700c0a20e0700c4a22e0700cca26e0700d0a28e0700d8a2ce0700e0a2ce0700e8a2ee0700f0a2ee0700f8a2ee070104a2ee07010ca2ee070118a2ee070124a2ce07012ca2ae07013ca26e070148a24e070154a20e070164a1ce070174a18e070184a16e070194a12e0701a4a10e0701b4a0ce0701c8a0ae0701d8a06e0701eca04e070200a02e0702149fee0702289fce07023c9fae0702549f8e0702689f6e0702809f2e0702989f0e0702b09ece0702c89e8e0702e49e2e0703049d8e07032c800000000000000000000000000018eae168aa05b0a516f28c5c0a1172381c0a1273381c0a1274381c0a1275381c0a1275b81c0a2276381c0a3277381c0a5277381c0a7277b81c0a9277b81c0ab277b81c0ae277b81c0b1277381c0b5276381c0b9275381c0bd274381c0c2273381c0c8271b81c0d027037060ef31843a8612e0185381c0dd285b81c0d9285b81c0d5286381c0d2286381c0cf286b81c0cc286b81c0c9286b81c0c6286b81c0c3286b81c0c1286b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨120,128,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13869 :=
  Segment.checked (readColumns 128 0x228e0702e0a26e0702d8a24e0702cca24e0702c4a22e0702bca20e0702b4a1ee0702aca1ee0702a4a1ce07029ca1ae070294a16e070290a14e070288a12e070280a0ee07027ca0ce070278a08e070274a04e070270a00e07026c9fce07026c9f6e0702689f2e0702689ece0702649e8e0702649e2e0702649dce0702689d8e0702689d2e0702689cce07026c9c6e0702709c09d16ea785b29f16a28059ca2163a94578a9100733805ece070364a00e070358a10e070350a1ee070348a2ae070344a36e07033ca40e070338a4ae070334a52e070330a5ae070330a62e07032ca6ae07032ca72e07032ca78e07032ca7ee07032ca84e070330a8ae070330a90e070334a94e070334a9ae070338a9ee07033caa2e070340aa4e070344aa8e070348aace07034caaee070354aaee070358ab0e07035cab0e070364ab0e070368ab0e070370aaee070374aaee01ab3886aae61aa3a86a4ef1a83d1448f2a73e54c8a2a5bfd52872a3c1958842a14395a8229e4615c802571f855c7c1571ec55a7a1559e4554781539dc54677177b81c0d54e9dcdeee0703452c7937e381c0ce479ece02e07032d0881382b81c0c9285381c0c7287381c0c5289381c0c328b381c0c128d381c0bf28fb81c0bd291b81c0bb293b81c0b9296381c0b6298b81c0b329b381c0b129db81c0ae2a0381c0ab2a2b81c0a92a5381c0a62a7b81c0a32a9b81c0a02ac381c09d2ae381c09a2b0381c0972b2381c0962b3b81c0952b5381c0952b6b81c0952b8381c0952b9b81c0952bb381c0962bcb81c0972bdb81c0982beb81c0992c0381c09b2c1381c09c2c2381c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13381 :=
  Segment.checked (readColumns 128 0x23ee0700e8a3ae0700e0a34e0700dca2ce0700d4a26e0700d0a1ee0702251232385b81c089448c4e0ce0702211030380b81c0b45a221102f47db81c0b45a21d0e2e47a381c0d56ab2994b45a21d0e2e675381c0de678b4daa2d1700b05d0e0700b09dae0700b09e4e0700b49eee0700b49f6e0700b49fee0700b8a04e0700bca0ce0700c0a10e0700c4a16e0700c8a1ae0700cca1ee0700d4a22e0700d8a26e0700e0a28e0700e8a2ae0700f0a2ce0700f8a2ce070100a2ee070108a2ee070114a2ce07011ca2ce070128a2ae070134a28e07013ca26e07014ca22e070158a20e070164a1ce070174a18e070184a14e070194a10e0701a4a0ee0701b4a0ae0701c4a08e0701d8a04e0701e8a02e0701fc9fee0702109fce0702249fae0702389f8e07024c9f6e0702649f4e0702789f2e0702909f0e0702a49ece0702bc9eae0702d89e6e0702f49e0e0703109d4e07033c80000000000000000000000000182b31672a85aca616e28c5c0a1172381c0a0273381c09f274b81c09f275b81c09f276b81c0a0277b81c0a1278381c0a2278b81c0a3279b81c0a5279b81c0a727a381c0a927a381c0ac27a381c0af279b81c0b2279381c0b6278381c0ba276b81c0be275381c0c3273381c0ca284c05c6e070348e1ef5188bb4624e1189381c0dc289b81c0d8289b81c0d4289b81c0d028a381c0cd28a381c0c928a381c0c628a381c0c328a381c0c028a381c0bd28a381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨120,128,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13756 :=
  Segment.checked (readColumns 128 0x220e0702e8a1ee0702e0a1ce0702d8a1ce0702d0a1ae0702c8a18e0702c0a16e0702b8a14e0702b0a12e0702a8a10e0702a0a0ee07029ca0ce070294a0ae070290a06e07028ca02e0702849fee0702809fce0702809f8e07027c9f2e0702789eee0702789e8e0702789e4e0702789dee0702789d8e0702789d4e0702789cee07027c9c8e07027c9c0a016f2845b6a216ba905a4a61662a058aac10000733805eee070364a02e070358a12e070350a20e070348a2ce070344a38e07033ca42e070338a4ce070334a56e070334a5ee070330a66e070330a6ee070330a76e070330a7ce070330a82e070330a88e070334a8ee070334a94e070338a98e070338a9ee07033caa2e070340aa6e070344aaae070348aace07034cab0e070350ab2e070354ab4e070358ab4e070360ab4e070364ab6e07036cab4e070370ab4e070378ab4e01acb8c6b0e71abbad3c902aabc1468a2a9bd54e872a8be952842a740156812a5c195a7f2a34395c7d2a045d5c7c29b4955c7a2571e455a781559dc554761541d454c741509d45e0e070355347637bb81c0d04a1dcdfae070335187a381381c0ca283381c0c8285b81c0c6287b81c0c4289b81c0c228bb81c0c028db81c0be290381c0bc292381c0b9294b81c0b7296b81c0b5299381c0b229c381c0b029eb81c0ad2a1381c0ab2a3b81c0a82a6381c0a62a8b81c0a32aab81c0a12ad381c09e2af381c09c2b1381c0992b3381c0982b4b81c0972b6b81c0972b8381c0962b9b81c0962bb381c0972bc381c0972bdb81c0982bf381c0992c0381c09a2c1381c09b2c2b81c09d2c3b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13384 :=
  Segment.checked (readColumns 128 0x23ee0700dca38e0700d8a32e0700d0a2ce0700c8a26e0700c4a1ee0702211030385b81c087438b8e0ce07021d0e2d380b81c0b359a190c2c47db81c0ca652cd6686430b15e8e0703519e2b375381c0de670a8daa2a1700a85cee0700a49dae0700a49e4e0700a89ece0700a89f4e0700ac9fce0700aca04e0700b0a0ae0700b4a10e0700b8a14e0700bca18e0700c0a1ce0700c8a20e0700cca22e0700d4a24e0700dca26e0700e4a28e0700eca28e0700f4a28e0700fca28e070108a28e070110a28e07011ca26e070128a24e070134a22e070140a1ee07014ca1ce07015ca18e07016ca16e070178a12e070188a10e070198a0ce0701aca0ae0701bca08e0701d0a04e0701e0a02e0701f4a00e0702089fee07021c9fce0702309fae0702489f8e07025c9f6e0702749f6e0702889f2e0702a09f0e0702b89ece0702d49e8e0702f09e2e0703109d6e070338800000000000000000000000000196ab169a985b4a31702845c6e0702809cae07027c9d0e07027c9d4e07027c9d8e07027c9dce0702809dee0702849e0e07028c9e4e0702909e4e0702989e6e0702a09e6e0702ac9e6e0702b89e4e0702c49e2e0702d49dee0702e49d8e0702f89d2e07030c9cce0703249c6e070344a16f71873b861ce3187381c0dd287b81c0d9287b81c0d5288381c0d2288381c0ce288381c0cb288381c0c8288381c0c5288381c0c2288381c0c0288381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨120,128,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13468 :=
  Segment.checked (readColumns 128 0x220e0702eca1ee0702e0a1ee0702d8a1ce0702cca1ce0702c4a1ae0702bca1ae0702b4a18e0702aca16e0702a4a14e07029ca12e070294a10e07028ca0ee070288a0ce070280a08e07027ca06e070278a02e0702749fee0702709fce07026c9f8e0702689f4e0702649eee0702609eae0702609e4e0702609e0e0702609dae0702609d4e0702609d0e0702649cae0702649c4e0702689be9a16da6c5ae9c1692745969f161a84572a410733805ece070364a00e070358a10e070350a1ee070348a2ce070340a38e070338a42e070334a4ce07032ca54e070328a5ee070324a66e070324a6ee070320a74e070320a7ce07031ca82e07031ca88e070320a8ee070320a94e070320a98e070324a9ee070324aa2e070328aa6e07032caaae070330aaee070334ab0e070338ab4e070340ab4e070344ab6e07034cab6e070350ab8e070358ab8e070360ab8e070364ab6e07036cab6e070374ab4e01acb886b0e61abbac6aaf01a9bd46a0fa1a7400695061a34346811619ac904001248d1077b81c0d427b381c0cf27db81c0cc27fb81c0ca281b81c0c8283b81c0c6285b81c0c4287b81c0c3289b81c0c128b381c0bf28d381c0bd28f381c0bc291b81c0ba293b81c0b8296381c0b6298b81c0b329b381c0b129e381c0af2a0b81c0ad2a3381c0ab2a5b81c0a82a8381c0a62aab81c0a32acb81c0a12af381c09f2b0b81c09d2b2b81c09c2b4381c09b2b5b81c09b2b7381c09a2b8b81c09a2ba381c09a2bbb81c09b2bcb81c09b2be381c09c2bf381c09e2c0381c09f2c1381c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13064 :=
  Segment.checked (readColumns 128 0x23ae0700f0a36e0700e8a30e0700e0a2ae0700d8a24e0700d4a1ce0702291433385381c089448c8e0ae0702251231380381c0b45a221103047d381c0ca652d16888440bd5e6e07034da22e375381c0de678b8daa2d1700b45cee0700b49dae0700b49e4e0700b49eee0700b49f6e0700b49fee0700b8a06e0700bca0ce0700bca12e0700c0a18e0700c8a1ee0700cca22e0700d0a26e0700d8a2ae0700dca2ce0700e4a30e0700eca32e0700f4a32e0700fca34e070104a34e070110a34e070118a34e070124a34e07012ca32e070138a30e070144a2ce070154a28e070160a24e070170a20e07017ca1ce07018ca18e07019ca14e0701aca10e0701c0a0ce0701d0a0ae0701e4a06e0701f4a02e070208a00e07021c9fce0702309fae0702489f6e07025c9f4e0702709f2e0702889eee0702a09ece0702b89e8e0702d49e4e0702f09dee0703109d2e07033880000000000000000000000000000196b016a2ac5b6a81702985c6e0702949cae0702949cee0702949d2e0702949d6e0702989d8e07029c9dae0702a09dce0702a89dee0702b09dee0702b89dee0702c49dee0702d09dce0702dc9d8e0702ec9d4e0702fc9d0e0703109cae0703289c4e070348a0ef81853bc616e4186381c0de286b81c0da286b81c0d6287381c0d2287b81c0cf287b81c0cc287b81c0c9288381c0c6288381c0c3288381c0c0288381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨120,128,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13275 :=
  Segment.checked (readColumns 128 0x86381c0bd285b81c0bb285b81c0b8285381c0b6284b81c0b4284b81c0b2284381c0b0283b81c0ae283b81c0ac283381c0aa282b81c0a8282381c0a7281b81c0a5280b81c0a4280381c0a327f381c0a227e381c0a027db81c09f27cb81c09f27bb81c09e27ab81c09d279b81c09d278381c09c277381c09c275b81c09c274b81c09d273381c09d271b81c09d2702785ba9f16ca805aaa1168a8c596a51612a0568b0100733805eee070364a02e070358a12e070350a20e070348a2ee070340a3ae070338a44e070334a4ee070330a58e07032ca60e070328a68e070324a70e070324a78e070324a80e070324a86e070324a8ce070324a92e070324a98e070324a9ee070328aa2e07032caa6e07032caaae070330aaee070334ab2e070338ab6e07033cab8e070344abae070348abae07034cabce070354abce07035cabce070360abce070368abce070370abce070378abae01ae38c6b6e81acbb06b0f11ab3d86a6fb1a8c0469b071a4c386891719dc8841268c14a224526881078381c0d427b381c0ce27e381c0cb280381c0c9282381c0c6284381c0c4286381c0c3288381c0c128a381c0bf28c381c0bd28e381c0bc290381c0ba292381c0b8294b81c0b6296b81c0b4299b81c0b229c381c0b029eb81c0ae2a1381c0ac2a4381c0aa2a6b81c0a82a9381c0a62abb81c0a42adb81c0a22b0381c0a02b2381c09e2b3b81c09d2b5381c09d2b7381c09c2b8b81c09c2ba381c09b2bb381c09c2bcb81c09c2be381c09c2bf381c09d2c0b81c09e2c1b81c0a02c2b81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 13072 :=
  Segment.checked (readColumns 128 0x8eb81c03928d381c03728c381c03528ab81c034289381c089448c8e1ce0702251231385381c088440bce0ae07021d0e2e380381c0b45a21d0e2d47db81c0ca652cd6686430b15e8e0703559c2c375381c0de670acdaa2a1700a85cee0700a89d8e0700a89e2e0700a89ece0700a89f4e0700ac9fce0700aca04e0700b0a0ce0700b4a12e0700b8a16e0700bca1ce0700c0a20e0700c4a24e0700cca26e0700d4a2ae0700d8a2ce0700e0a2ee0700e8a2ee0700f0a30e0700fca30e070104a30e07010ca30e070118a2ee070124a2ce070130a2ae07013ca28e070148a24e070158a20e070164a1ce070174a1ae070184a16e070194a12e0701a4a10e0701b4a0ce0701c8a0ae0701dca06e0701eca04e070200a00e0702149fee07022c9fce0702409fae0702549f6e07026c9f4e0702849f2e07029c9eee0702b49eae0702cc9e6e0702ec9e0e07030c9d4e07033880000000000000000000000000000192b11692ac5b2a816fa985c4e0702949c8e0702909cce0702909d0e0702909d4e0702949d6e0702989d8e07029c9dae0702a49dce0702ac9dce0702b49dce0702c09dce0702cc9dae0702d89d8e0702e89d4e0702fc9d0e0703109cae0703289c4e070348820cf1183b9c610e0184b81c0db284b81c0d8285381c0d4285b81c0d1285b81c0ce285b81c0cb286381c0c8286381c0c5286381c0c2286381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨112,128,192,224,77824,98304⟩ := (cutF 88064 (cutA 120 (cutB 208 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutB 208 (cutF 82944 b4_ok b5_ok) (cutF 82944 b6_ok b7_ok))) (cutA 120 (cutB 208 (cutF 93184 b8_ok b9_ok) (cutF 93184 b10_ok b11_ok)) (cutB 208 (cutF 93184 b12_ok b13_ok) (cutF 93184 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
