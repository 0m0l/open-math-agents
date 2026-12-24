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
def b0 : Box := ⟨112,120,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14023 :=
  Segment.checked (readColumns 128 0x8ab81c0b728ab81c0b428a381c0b228a381c0b028a381c0ad289b81c0ab289b81c0a9289381c0a6288b81c0a4288381c0a2288381c0a0287b81c09e286b81c09d286381c09b285b81c09a284b81c098283b81c097283381c096282381c095281381c094280381c09327f381c09227e381c09127cb81c09127bb81c09127a381c090278b81c090277381c090275b81c090274381c090272b81c091271381c09126f2445b292169a4c59693161a5057496179b81c0db57a6cdfae070360a0ce070354a1ae070348a26e07033ca30e070334a3ce07032ca46e070324a4ee07031ca56e070314a5ee070310a66e07030ca6ee070308a74e070304a7ae070304a82e070304a86e070304a8ce070304a92e070308a96e070308a9ae07030ca9ee070310aa2e070314aa6e07031caaae070320aace070328aaee07032caaee070334ab0e07033cab0e070344ab0e07034cab0e070354ab0e07035cab0e070364aaee07036caace070374aaae01aa38c6a6e71a8bb069ef11a63d8692fc1a34086850a19e4486651e1000076381c0d6279381c0d127bb81c0ce27db81c0cb27fb81c0ca281381c0c8283381c0c7284b81c0c5286b81c0c4288b81c0c328a381c0c128c381c0c028e381c0be290b81c0bc292b81c0bb295381c0b9297b81c0b729ab81c0b529d381c0b329fb81c0b02a2381c0ae2a4b81c0ab2a7381c0a92a9b81c0a62abb81c0a32adb81c0a12af381c0a02b1381c09e2b2b81c09d2b4381c09d2b5b81c09d2b6b81c09c2b8381c09d2b9b81c09d2bab81c09e2bc381c09f2bd381c0a02be381c0a22bf381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12756 :=
  Segment.checked (readColumns 128 0x234e070100a2ee0700fca28e0700f4a22e0700eca1ae0700e8a14e0702351a39382b81c08c460dce00e07022d163637db81c0b65b22d163547a381c0cb65ad96c8b458d55d8e070371a03436a8cc5c033173b81c033276b81c033279381c03327bb81c03327e381c033280381c034282381c034284381c035285b81c036287b81c037289381c03828a381c03928bb81c03b28cb81c03c28db81c03e28e381c04028f381c04228fb81c044290b81c046290b81c048291381c04a291b81c04d291b81c04f291b81c052291381c055290b81c05828f381c05c28e381c05f28cb81c06328bb81c06628a381c06a288b81c06e287381c072285b81c076284b81c07b283381c07f282381c084280b81c08927fb81c08e27eb81c09327db81c09827cb81c09d27bb81c0a327ab81c0a9279b81c0af278b81c0b5277b81c0bc276b81c0c3274b81c0cd2000000000000000000000000000000652d85a8b016dab45c0ab171b81c0a9272b81c0a9273381c0a9274381c0a9274b81c0aa275b81c0ab276381c0ac276381c0ae276b81c0b0276b81c0b3276b81c0b5276381c0b8275b81c0bc275381c0c0274381c0c5272b81c0ca271b81c0d1283be9c0dc2863bc61ae5187381c0de287b81c0da288381c0d7288b81c0d3289381c0cf289381c0cc289b81c0c928a381c0c628a381c0c228ab81c0bf28ab81c0bd28ab81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨112,120,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14222 :=
  Segment.checked (readColumns 128 0x220e0702e8a20e0702e0a20e0702d4a20e0702cca20e0702c0a1ee0702b8a1ee0702aca1ce0702a4a1ce07029ca1ae070294a1ae07028ca18e070284a16e07027ca14e070274a10e070270a0ee070268a0ce070264a08e07025ca04e070258a02e0702549fee0702509fae07024c9f6e0702489f2e0702449ece0702449e8e0702409e4e0702409dee07023c9d8e07023c9d2e07023c9cce07023c9c6e07023c9be9016da405a8901662445889115e2485e6e07036d649637f381c0d853a6ce0ce070350a1ae070344a26e070338a32e070330a3ee070324a46e070318a50e070310a58e070308a62e070300a6ae0702fca70e0702f8a78e0702f4a7ee0702f0a84e0702f0a8ae0702f0a90e0702f0a96e0702f0a9ae0702f4a9ee0702f8aa4e0702f8aa8e070300aaae070304aaee070308ab2e070310ab4e070318ab4e070320ab6e070328ab8e070330ab8e070338ab8e070340ab8e070348ab8e070350ab8e070358ab6e070364ab6e07036cab4e070374ab0e01abb906ace81aa3b46a4f21a7be0698fe1a4c1068b0b19fc4c6711d10075381c0d4278b81c0cf27ab81c0cb27cb81c0c927eb81c0c7280381c0c6281b81c0c4283381c0c3284b81c0c2286381c0c1288381c0c0289b81c0bf28bb81c0be28d381c0bd28fb81c0bc291b81c0ba294381c0b9296b81c0b7299b81c0b629cb81c0b429fb81c0b32a2b81c0b12a5381c0af2a7b81c0ad2aa381c0aa2ac381c0a92adb81c0a72afb81c0a62b1381c0a42b2b81c0a32b4381c0a32b5b81c0a22b7381c0a22b8381c0a22b9b81c0a22bab81c0a32bc381c0a42bd381c0a52be381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12916 :=
  Segment.checked (readColumns 128 0x22ee070108a2ae070100a24e0700fca1ee0700f4a18e0700f0a10e0702351a3a382381c08d468e4e00e070231183837d381c0b65b231183747a381c0cb65ad96c8b458d95d8e070371a03536a8d45c034173b81c034276b81c034279381c03427b381c03427db81c03427fb81c034281b81c035283b81c035285381c036287381c037288b81c03828a381c03928bb81c03b28d381c03c28e381c03e28f381c03f290381c041291381c043291b81c045292381c047292b81c04a293381c04c293381c04f293b81c051293b81c054292b81c057292381c05b290b81c05e28fb81c06128e381c06528cb81c06928b381c06d289b81c071287b81c075286381c079284b81c07e283b81c083282381c087280b81c08c27fb81c09127e381c09727d381c09c27c381c0a127b381c0a7279b81c0ad278b81c0b4277b81c0bb276381c0c3298c91d0e070334e6b1919ac486690f19943066309197c1c65b05195c1065303193c0c6490319140c63f0418dc1462d08100000000000000000068adc5b2b316fac45c0af171b81c0af272381c0af272b81c0af273381c0b0273b81c0b1274381c0b3274381c0b5274b81c0b8274b81c0bb274381c0be273b81c0c2273381c0c6272381c0cb271381c0d2270374602f4181bac60ae1183381c0dd284381c0d9284b81c0d6285b81c0d2286381c0cf286b81c0cc286b81c0c9287381c0c6287b81c0c3287b81c0c0288381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨112,120,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13843 :=
  Segment.checked (readColumns 128 0x88b81c0b9288381c0b7288381c0b4288381c0b2287b81c0b0287b81c0ae287381c0ab287381c0a9286b81c0a7286381c0a5285b81c0a3285381c0a1284b81c0a0284381c09e283381c09d282b81c09c281b81c09a281381c099280381c09827f381c09727e381c09627d381c09627c381c09527ab81c094279b81c094278381c094276b81c094275b81c094274381c094272b81c095271381c09526f2545b49616aa5c59c9816326457c9a15aa745e6e07036c9fce07035ca0ce070354a1ae070348a28e070340a34e070338a3ee070330a48e070328a52e070320a5ae07031ca62e070314a6ae070310a72e070310a78e07030ca7ee07030ca84e07030ca8ae07030ca90e07030ca96e070310a9ae070310a9ee070314aa4e070318aa6e07031caaae070320aaee070324ab0e07032cab2e070330ab4e070338ab4e070340ab6e070348ab6e070350ab6e070354ab6e07035cab4e070364ab4e070370ab2e070378ab0e01abb906aae91aa3b46a4f21a7be0698fe1a4c1068b0b19fc4c66f1e1000076381c0d5279b81c0d027c381c0cc27e381c0ca280381c0c8282381c0c6283b81c0c5285b81c0c3287381c0c2289381c0c128b381c0bf28d381c0be28f381c0bc291381c0bb293b81c0b9296381c0b7298b81c0b529b381c0b429db81c0b22a0b81c0b02a3381c0ae2a5b81c0ab2a8381c0a92aab81c0a72acb81c0a42aeb81c0a32b0b81c0a12b2381c0a02b3b81c09f2b5381c09e2b6b81c09e2b8381c09e2b9b81c09e2bab81c09e2bc381c09f2bd381c0a02be381c0a12bfb81c0a32c0b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12754 :=
  Segment.checked (readColumns 128 0x234e0700f4a2ee0700f0a28e0700e8a22e0700e0a1ae0700dca14e07022d1636382b81c08b458d4e00e070229143437db81c0b55aa29143347a381c0cb65ad56a89448c95d8e070371a03136a0c05c030173b81c030276b81c030279381c03027b381c03027db81c03027fb81c031281b81c031283b81c032285381c033287381c034288b81c035289b81c03628ab81c03828c381c03928cb81c03b28db81c03d28e381c03f28f381c04128f381c04328fb81c045290381c048290381c04a290381c04d290381c05028fb81c05328eb81c05628db81c05928cb81c05d28b381c06028a381c064288b81c068287b81c06c286381c070285381c074284381c079282b81c07d281b81c082280b81c08727fb81c08c27eb81c09127e381c09627d381c09c27c381c0a127b381c0a727ab81c0ad279b81c0b4278b81c0bb277381c0c3275381c0cc2000000000000000000000000000000642d85a6af16d2b05c0aa171381c0a9272381c0a8273381c0a8273b81c0a8274b81c0a9275381c0aa275b81c0ab276381c0ad276381c0af276381c0b2276381c0b4276381c0b8275b81c0bb274b81c0bf273b81c0c4272b81c0ca271b81c0d127037060ef11843a0614e0185b81c0dc286381c0d8286b81c0d5287381c0d1287381c0ce287b81c0cb288381c0c8288381c0c5288381c0c2288b81c0bf288b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨112,120,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14029 :=
  Segment.checked (readColumns 128 0x216e0702f4a16e0702e8a16e0702e0a16e0702d4a16e0702cca16e0702c4a14e0702b8a14e0702b0a12e0702a8a12e0702a0a10e070298a10e070290a0ee070288a0ae070284a08e07027ca06e070278a02e070270a00e07026c9fce0702689fae0702609f6e0702609f2e07025c9eee0702589eae0702549e6e0702509e0e0702509dce07024c9d6e07024c9d2e07024c9cce07024c9c6e07024c9c09416da505ac9416825458e9616025856e9817a381c0db55278dfce07035ca0ee070350a1ce070344a28e07033ca34e070330a40e070328a4ae070320a54e070318a5ce070310a64e070308a6ce070304a74e070300a7ae0702fca82e0702f8a88e0702f8a8ee0702f8a94e0702f8a9ae0702f8a9ee0702fcaa2e070300aa8e070300aace070304ab0e070308ab2e070310ab6e070314ab8e07031cabae070324abae07032cabce070334abce07033cabee070344abee07034cabee070354abce07035cabce070368abae070370ab8e070378ab6e11ad3986b0ea1ab3bc6a8f41a93e869f001a5c1868f0d1a14546771f10075b81c0d4279381c0ce27b381c0ca27d381c0c827f381c0c6280b81c0c4282381c0c2284381c0c1285b81c0c0287381c0bf288b81c0be28ab81c0bd28c381c0bc28e381c0bb290381c0b9292b81c0b8295381c0b7297b81c0b629ab81c0b429db81c0b32a0b81c0b12a3b81c0b02a6381c0ae2a8b81c0ac2ab381c0aa2ad381c0a92af381c0a82b0b81c0a62b2381c0a52b4381c0a52b5b81c0a42b7381c0a32b8381c0a32b9b81c0a32bb381c0a32bc381c0a42bd381c0a52beb81c0a62bfb81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12621 :=
  Segment.checked (readColumns 128 0x8bb81c03f28ab81c03e289381c03c287b81c03a286381c08d468e4e10e0702311837382381c08b458d8e00e07022d163537d381c0b55aa29143447a381c0cb65ad56a8a450cd5d8e0703719e3236a0c85c031173381c031276381c031278b81c03127b381c03127d381c03127f381c031281381c032283381c033284b81c033286b81c034288381c035289b81c03628b381c03828cb81c03928db81c03b28eb81c03c28f381c03e290381c040290b81c042291381c045291b81c047291b81c04a291b81c04c291b81c04f291b81c052290b81c055290381c05828eb81c05c28db81c05f28c381c06328b381c067289b81c06b288381c06f286b81c073285b81c077284381c07c283381c081281b81c086280b81c08a27fb81c09027eb81c09527db81c09a27cb81c0a027bb81c0a627ab81c0ac279381c0b3278381c0ba276b81c0c2274b81c0cc29649065f1b19746065915195c4865310193c3c64b0e1914346410d18e43862f111000000000000000000000682d85b0b216f2bc5c0ae171381c0ae272381c0ae272b81c0ae273381c0af273b81c0b0274381c0b2274381c0b4274381c0b7274381c0ba274381c0bd273b81c0c1273381c0c5272381c0cb271381c0d127037441f8f017fb90604e0181b81c0db282b81c0d8283381c0d5283b81c0d1284381c0ce284b81c0cb285381c0c8285381c0c5285b81c0c2285b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨120,128,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14067 :=
  Segment.checked (readColumns 128 0x8a381c0b9289b81c0b6289b81c0b4289b81c0b1289b81c0af289381c0ac289381c0aa288b81c0a8288b81c0a6288381c0a4287b81c0a2287381c0a0286b81c09e286381c09c285b81c09b284b81c099284381c098283381c096282b81c095281b81c094280b81c09327fb81c09227eb81c09127db81c09027c381c09027b381c08f279b81c08f278381c08f276b81c08f275381c08f273b81c08f272381c08f2702405ba9016c2445a291164a4858293172b81709527b381c0da56a68dfee07035ca0ee070350a1ce070344a28e07033ca34e070330a3ee070328a48e070320a52e070318a5ae070310a62e07030ca6ae070308a70e070304a78e070300a7ee070300a84e070300a8ae070300a90e070300a94e070300a9ae070304a9ee070308aa2e07030caa6e070310aaae070314aace070318ab0e070320ab2e070328ab2e070330ab4e070338ab4e070340ab6e070344ab6e07034cab4e070354ab4e07035cab4e070368ab2e070370ab0e070378aaee01ab3946a8e91a93b86a0f31a6be4694ff1a3c146850c19e45466323100076b81c0d4279b81c0d027bb81c0cd27db81c0cb27f381c0c9281381c0c7282b81c0c6284b81c0c5286381c0c3287b81c0c2289b81c0c128bb81c0bf28db81c0be28fb81c0bc291b81c0ba294381c0b9296b81c0b7299b81c0b529c381c0b329f381c0b02a1b81c0ae2a4381c0ab2a6b81c0a92a9381c0a62ab381c0a32ad381c0a22af381c0a02b0b81c09f2b2381c09e2b3b81c09d2b5381c09d2b6b81c09d2b7b81c09d2b9381c09e2ba381c09e2bbb81c0a02bcb81c0a12bdb81c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12727 :=
  Segment.checked (readColumns 128 0x238e07010ca32e070104a2ce0700fca26e0700f8a20e0700f0a1ae0702391c3b384b81c08d468e4e08e070231183837fb81c08c460dcdf4e0702d96c8b458d91e6e070359accb65ad96c8b458d59d4e070379a03536b0d05c4e0700d09d0e0700cc9dae0700cc9e6e0700cc9eee0700d09f8e0700d0a00e0700d0a08e0700d4a0ee0700d4a16e0700d8a1ce0700dca24e0700e0a28e0700e8a2ee0700eca32e0700f4a36e0700f8a3ae070100a3ce070108a40e070110a42e070118a44e070120a46e07012ca46e070134a46e070140a46e070148a46e070154a42e070164a3ee070170a3ae07017ca34e07018ca2ee07019ca28e0701a8a22e0701b8a1ce0701cca18e0701dca12e0701eca0ce070200a08e070210a02e0702249fee0702389fae07024c9f6e0702609f2e0702789eee07028c9eae0702a49e6e0702bc9e2e0702d89dee0702f49d8e0703149cee07033c8000000000000000000000000000000198b916b2c85baaf1702b45c6e0702b09cae0702b09cee0702b09d0e0702b49d2e0702b49d4e0702bc9d6e0702c09d8e0702c89d8e0702d09d8e0702dc9d8e0702e89d6e0702f89d2e0703089cee0703189cae0703309c4e07034ca0cf71853b4616e2186381c0dd286b81c0d9287381c0d5287b81c0d2288381c0ce288b81c0cb289381c0c8289381c0c5289b81c0c2289b81c0bf289b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨120,128,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14241 :=
  Segment.checked (readColumns 128 0x21ce0702f0a1ce0702e8a1ce0702dca1ce0702d0a1ce0702c8a1ce0702c0a1ce0702b4a1ae0702aca1ae0702a4a18e070298a18e070290a16e070288a16e070280a12e070278a10e070274a0ee07026ca0ce070268a08e070260a06e07025ca02e0702589fee0702509fce07024c9f8e0702489f4e0702489eee0702449eae0702409e6e07023c9e0e07023c9dce0702389d6e0702389d0e0702389cae0702389c4e0702389bc8e16ca3c5a48f16523c58690172b81749227b381c0da58254e00e07035d4c9b384381c0d4287b81c0d128ab81c0ce28db81c0cb290381c0c8292b81c0c5295381c0c3297381c0c1299381c0bf29b381c0be29d381c0bc29eb81c0bb2a0b81c0bb2a2381c0ba2a3b81c0ba2a5381c0bb2a6381c0bb2a7b81c0bb2a8b81c0bc2a9b81c0bd2aab81c0be2abb81c0bf2acb81c0c12ad381c0c32adb81c0c42ae381c0c62aeb81c0c82af381c0cb2af381c0cd2af381c0cf2af381c0d12af381c0d32af381c0d52af381c0d72aeb81c0da2ae381c0dc2adb806b4e21ac3986aeeb1aabc06a4f51a83ec69b011a4c1c68b0e1a045866f211075b81c0d3278b81c0ce27ab81c0ca27cb81c0c827e381c0c627fb81c0c5281381c0c3282b81c0c2284381c0c1285b81c0c0287381c0bf288b81c0bf28ab81c0bd28c381c0bc28e381c0bb290b81c0ba293381c0b9295b81c0b7298381c0b629bb81c0b429eb81c0b32a1b81c0b12a4b81c0af2a7381c0ad2a9b81c0ab2abb81c0a92ad381c0a72af381c0a62b0b81c0a52b2381c0a42b3b81c0a32b5381c0a32b6b81c0a22b7b81c0a32b9381c0a32ba381c0a32bbb81c0a42bcb81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12992 :=
  Segment.checked (readColumns 128 0x232e070114a2ee07010ca28e070104a24e0700fca1ee0700f8a16e0702391c3c384381c08e470ece06e0702351a3a37fb81c0b75ba351a3947cb81c0b65b2311838479381c0d66b345a2cb65ad96c8c460dddd2e070379a03636b0d45c035173b81c034276b81c034279381c03427b381c03427db81c03527fb81c035281b81c035283381c036285381c037286b81c038288381c03928a381c03a28b381c03b28cb81c03c28e381c03e28f381c040290381c041291381c043291b81c046292381c048292b81c04a293381c04d293b81c04f293b81c052293b81c055293381c058292381c05b291381c05e28fb81c06228e381c06528cb81c06928b381c06d289b81c071288381c075286381c07a284b81c07e283b81c083282381c088280b81c08d27fb81c09227e381c09727d381c09c27bb81c0a227ab81c0a8279b81c0ae278b81c0b5277381c0bc275b81c0c429a47dcee07033ce6d1519b44066b0d199c286650719841065d02196404655001943fc64cff1923fc6430018f4006370218b41061f0a100000000000000000692e85b4b61702cc5c4e0702c89c6e0702c89c8e0702c89cae0702cc9cce0702d09cee0702d49d0e0702dc9d0e0702e89d0e0702f09cee0703009cee07030c9cae0703209c8e0703349c4e07035081fcf2180ba0606e0182b81c0dc283381c0d8284381c0d5284b81c0d2285381c0ce285b81c0cb286381c0c8286b81c0c5286b81c0c2287381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨120,128,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13882 :=
  Segment.checked (readColumns 128 0x21ee0702eca1ee0702e4a1ee0702d8a1ee0702d0a1ce0702c4a1ce0702bca1ae0702b4a1ae0702aca18e0702a4a18e070298a16e070290a14e07028ca12e070284a10e07027ca0ee070278a0ae070270a08e07026ca04e070268a00e0702609fee07025c9fae0702589f6e0702549f2e0702549eee0702509e8e07024c9e4e07024c9dee07024c9dae07024c9d4e07024c9cee07024c9c8e07024c9c09416ea505b295169a545989616225c57a98173381649c27b381c0da280381c0d7284381c0d4287b81c0d128ab81c0cf28db81c0cd290381c0cb292b81c0c9295381c0c7297381c0c6299b81c0c429b381c0c329d381c0c329f381c0c22a0b81c0c22a2381c0c22a3b81c0c22a5381c0c22a6381c0c22a7b81c0c32a8b81c0c42a9b81c0c42aab81c0c52abb81c0c72acb81c0c82ad381c0c92adb81c0cb2ae381c0cd2ae381c0cf2aeb81c0d12aeb81c0d22aeb81c0d42aeb81c0d62aeb81c0d82ae381c0da2ae381c0dc2adb806b4e21ac3986aeeb1aabc06a6f51a83e869b001a541868b0e1a045866d22100076b81c0d427a381c0cf27c381c0cc27e381c0c9280381c0c7281b81c0c6283b81c0c4285381c0c3286b81c0c2288b81c0c028a381c0bf28c381c0bd28e381c0bc290381c0ba292b81c0b9295381c0b7297b81c0b529a381c0b329d381c0b229fb81c0b02a2b81c0ad2a5381c0ab2a7b81c0a92aa381c0a72ac381c0a42ae381c0a32b0381c0a22b1b81c0a02b3381c09f2b4b81c09f2b6381c09e2b7b81c09e2b9381c09e2bab81c09f2bbb81c09f2bd381c0a02be381c0a12bf381c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12721 :=
  Segment.checked (readColumns 128 0x236e070100a32e0700f8a2ce0700f0a26e0700eca20e0700e4a1ae0702311838384b81c08b458d8e08e07022d1635380381c0b55aa29143447d381c0b55aa291433479b81c0d66b345a2cb65ad56a89448c9dd4e0703799e3236b0c45c031173b81c030276b81c030279381c03027bb81c03127db81c03127fb81c031281b81c032283b81c033285381c033286b81c034288b81c035289b81c03728b381c03828c381c03a28d381c03b28db81c03d28eb81c03f28f381c04128fb81c043290381c046290381c048290381c04b290381c04d290381c05028fb81c05328eb81c05628db81c05928cb81c05d28bb81c06128a381c064289381c068287b81c06c286b81c070285381c075284381c079282b81c07e281b81c083280b81c08727fb81c08c27eb81c09227db81c09727cb81c09c27c381c0a227b381c0a827a381c0ae279381c0b5278381c0bc276b81c0c4274381c0cf20000000000000000000000000000000652e05a8b216dab85c0ad171381c0ac272381c0ab273381c0ab273b81c0ac274b81c0ad275381c0ae275b81c0af275b81c0b1275b81c0b4275b81c0b6275b81c0ba275381c0bd274b81c0c1273b81c0c6272b81c0cc271381c0d320833c060ee5184381c0de284b81c0db285381c0d7285b81c0d4286381c0d0286b81c0cd287381c0ca287381c0c7287b81c0c4287b81c0c1287b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨120,128,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 14045 :=
  Segment.checked (readColumns 128 0x214e0702fca14e0702f0a14e0702e8a14e0702dca14e0702d4a12e0702c8a12e0702c0a12e0702b8a10e0702b0a10e0702a4a0ee07029ca0ee070294a0ce07028ca0ae070288a08e070280a06e070278a02e070274a00e0702709fee0702689fae0702649f6e0702609f4e07025c9f0e0702589ece0702549e8e0702509e2e0702509dee07024c9dae07024c9d4e0702489d0e0702489cae0702489c4e0702489bc9316d24c5aa9316725058c9415f2545cce05aa5c9ece070369509e380381c0d6284b81c0d3288381c0d128b381c0ce28e381c0cb290b81c0c9293381c0c7295b81c0c5297b81c0c329a381c0c129c381c0c029db81c0bf29fb81c0be2a1381c0bd2a3381c0bd2a4b81c0bd2a5b81c0bd2a7381c0bd2a8b81c0be2a9b81c0be2aab81c0bf2abb81c0c02acb81c0c12adb81c0c22aeb81c0c42af381c0c62afb81c0c82afb81c0ca2b0381c0cc2b0381c0ce2b0b81c0d02b0b81c0d22b0b81c0d42b0381c0d62b0381c0d82afb81c0db2afb81c0dd2af3806b8e41adba06b2ed1abbc86aaf71a93f06a1021a6424691101a1460675231076381c0d2279381c0cd27b381c0c927d381c0c727eb81c0c5280b81c0c3282381c0c2283b81c0c0285381c0bf286b81c0be288381c0bd289b81c0bc28bb81c0bb28d381c0ba28f381c0b9291b81c0b8293b81c0b7296381c0b5299381c0b429c381c0b329fb81c0b12a2b81c0b02a5b81c0ae2a8381c0ac2aab81c0ab2acb81c0a92aeb81c0a82b0381c0a72b1b81c0a62b3b81c0a52b5381c0a42b6b81c0a42b7b81c0a32b9381c0a32bab81c0a42bbb81c0a42bd381c0a52be381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12692 :=
  Segment.checked (readColumns 128 0x8c381c04228b381c04028a381c03e288b81c03d287381c03b285b81c08d468e4e10e0702311838381b81c08c460dcdfee0702d96c8b458d91f2e07032d96b65b22d1635579b81c0d5680d0dd2e0703799e3336a8c85c032173b81c032276381c031278b81c03127b381c03127d381c03227f381c032281381c032283381c033284b81c034286381c035287b81c036289381c03728ab81c03828c381c03a28db81c03b28eb81c03d28fb81c03f290381c041290b81c043291381c045291b81c047291b81c04a292381c04c292381c04f291b81c052291381c055290381c05928f381c05c28db81c05f28cb81c06328b381c067289b81c06b288381c06f286b81c073285b81c078284381c07c283381c081281b81c086280b81c08b27fb81c09027e381c09527d381c09b27c381c0a127b381c0a727a381c0ad279381c0b4277b81c0bb276381c0c4274381c0cf29847866318197c5465d1219643c6570d194c2c64f0a192c246470819042063b0918cc2c6251010000000000000000000068ae05b2b416fac85c0b1171b81c0b1272381c0b1272b81c0b2273381c0b3273b81c0b4273b81c0b6273b81c0b9273b81c0bc273b81c0bf273381c0c3272b81c0c7272381c0cc271381c0d32007d3b85fce2180381c0de281381c0da281b81c0d7282b81c0d4283381c0d1283b81c0cd283b81c0ca284381c0c7284b81c0c4284b81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨112,120,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13647 :=
  Segment.checked (readColumns 128 0x218e0702f0a18e0702e8a18e0702dca16e0702d4a16e0702cca14e0702c4a14e0702b8a12e0702b0a12e0702a8a10e0702a0a0ee07029ca0ce070294a0ae07028ca06e070288a04e070280a02e07027c9fee0702789fae0702749f8e0702709f4e07026c9f0e0702689ece0702649e8e0702649e2e0702609dee0702609d8e0702609d2e0702609cee0702649c8e0702649c09916f2685b49b16aa6c59e9c16427857e9f15ba8841e8e0703689fee07035ca0ee070350a1ce070348a2ae070340a36e070338a40e070330a4ae070328a54e070324a5ce070320a66e07031ca6ee070318a74e070314a7ce070314a82e070314a88e070310a8ee070314a94e070314a9ae070314a9ee070318aa4e070318aa8e07031caace070320aaee070324ab2e070328ab4e070330ab6e070334ab8e07033cabae070344abae07034cabae070350abae070358abae070360abae070368ab8e070370ab8e070378ab6e11acb986b0ea1ab3bc6a8f41a93e469eff1a64146910c1a1c506771f1000076b81c0d527a381c0cf27cb81c0cb27eb81c0c9280b81c0c7282b81c0c5284b81c0c3286381c0c2288381c0c0289b81c0bf28bb81c0bd28db81c0bc28fb81c0ba292381c0b9294381c0b7296b81c0b5299381c0b429c381c0b229eb81c0b02a1b81c0af2a4381c0ad2a6b81c0ab2a9381c0a92abb81c0a72adb81c0a52b0381c0a32b1b81c0a22b3381c0a12b5381c0a02b6b81c0a02b8381c09f2b9b81c09f2bab81c09f2bc381c09f2bd381c0a02beb81c0a12bfb81c0a22c0b81c0a32c1b81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12754 :=
  Segment.checked (readColumns 128 0x8cb81c03b28bb81c03928a381c037288b81c036286b81c08a450d0e14e0702291433382b81c089448c8e02e070225123137db81c0b45a221103047a381c0d56ab2994b45a221102f676381c0dc678b8da82e1700b45cce0700b49d8e0700b49e2e0700b49ece0700b49f4e0700b49fce0700b8a04e0700b8a0ce0700bca12e0700c0a1ae0700c4a20e0700c8a24e0700cca28e0700d4a2ce0700dca30e0700e0a32e0700e8a36e0700f0a38e0700f8a38e070100a3ae07010ca3ae070114a3ae070120a3ae070128a3ae070134a38e070140a34e07014ca30e07015ca2ce070168a28e070178a24e070188a1ee070198a1ae0701a8a16e0701b8a12e0701c8a0ee0701dca0ae0701eca06e070200a04e070214a00e0702289fce07023c9f8e0702549f6e0702689f2e0702809f0e0702989ece0702b09e8e0702cc9e4e0702e89dee0703089d4e07033080000000000000000000000000000018cb6168ab85b0ab16f2a45c0a8171b81c0a7272b81c0a7273b81c0a7274381c0a8274b81c0a9275381c0ab275b81c0ac275b81c0ae276381c0b1275b81c0b4275b81c0b7275381c0bb274b81c0bf273b81c0c4272b81c0c9271b81c0d0270370604f5181bb060ae2183381c0dd284381c0da284b81c0d6284b81c0d3285381c0d0285b81c0cd285b81c0ca286381c0c7286381c0c4286381c0c1286381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨112,120,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13823 :=
  Segment.checked (readColumns 128 0x83b81c0c0283b81c0bd283b81c0bb283381c0b9283381c0b6283381c0b4283381c0b2282b81c0b0282b81c0ad282381c0ab282381c0a9281b81c0a7281381c0a6280b81c0a4280381c0a327f381c0a127eb81c0a027db81c09f27d381c09d27c381c09c27bb81c09b27ab81c09b279b81c09a278b81c099277b81c099276381c098275381c098273b81c097272b81c098271381c09826fa605b69816ba645a29a1652685849c15d274560a117a381c0da27fb81c0d7284381c0d4287b81c0d128ab81c0cf28db81c0cd290b81c0cb293381c0c9295b81c0c7297b81c0c529a381c0c429c381c0c329e381c0c229fb81c0c12a1b81c0c02a3381c0c02a4b81c0c02a6381c0c02a7b81c0c02a8b81c0c12aa381c0c12ab381c0c22ac381c0c32ad381c0c42ae381c0c52aeb81c0c72af381c0c92afb81c0ca2b0381c0cc2b0381c0ce2b0b81c0d02b0b81c0d22b0b81c0d42b0b81c0d62b0b81c0d82b0381c0db2afb81c0dd2af3806bae31ae39c6b4ec1acbc46aef61aa3ec6a3011a74206950e1a2c5867d2010076381c0d3279381c0cd27bb81c0c927db81c0c627fb81c0c4281b81c0c2283381c0c1284b81c0bf286381c0be288381c0bd289b81c0bc28b381c0bb28d381c0ba28f381c0b9291381c0b7293b81c0b6295b81c0b5298381c0b429b381c0b329e381c0b12a1b81c0b02a4b81c0af2a7381c0ad2a9b81c0ac2ac381c0aa2aeb81c0a92b0381c0a82b2381c0a72b3b81c0a62b5381c0a52b6b81c0a52b8381c0a42b9b81c0a42bb381c0a42bc381c0a42bdb81c0a52beb81c0a52bfb81c0a62c1381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12395 :=
  Segment.checked (readColumns 128 0x22ee0700f4a28e0700eca24e0700e4a1ee0700dca18e07022d1636384381c08a450d0e08e0702291433380381c0b55aa25123247d381c0b55aa25123147a381c0d56ab2994b45a2211030676381c0dc678bcda82f1700b85cce0700b89d8e0700b89e2e0700b89eae0700b89f2e0700b89fce0700b8a02e0700bca0ae0700c0a10e0700c0a18e0700c4a1ee0700c8a24e0700d0a2ae0700d4a2ee0700d8a34e0700e0a36e0700e8a3ae0700f0a3ce0700f8a3ee070100a40e070108a40e070110a40e07011ca42e070128a40e070130a40e07013ca3ce070148a38e070158a34e070164a30e070174a2ae070180a26e070190a22e0701a0a1ce0701b4a18e0701c4a14e0701d4a10e0701e8a0ae0701fca06e070210a02e0702249fee0702389fae07024c9f8e0702649f4e07027c9f0e0702949ece0702ac9e8e0702c89e2e0702e49dce0703049d4e07032c80000000000000000000000000000000019eb516bac45baae1702b45c4e0702b49c8e0702b49cae0702b49cce0702b89cee0702bc9cee0702c49d0e0702cc9d0e0702d89d0e0702e49cee0702f09cce0703009cae0703149c8e0703289c4e0703449c0dc1007c3a45f8e117f381c0dd280381c0da280b81c0d7281b81c0d4282381c0d1282381c0ce282b81c0cb283381c0c8283381c0c5283b81c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨112,120,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13421 :=
  Segment.checked (readColumns 128 0x84381c0bf283b81c0bd283b81c0ba283b81c0b8283381c0b6283381c0b4282b81c0b2282381c0b0282381c0ae281b81c0ac281381c0aa280b81c0a8280381c0a727fb81c0a627eb81c0a427e381c0a327d381c0a227cb81c0a127bb81c0a027ab81c09f279b81c09e278b81c09e277b81c09d276b81c09d275381c09d274381c09d272b81c09d271381c09e2702785b89f16ca7c5a8a1167a88590a415fa98564ad1007a381c0da27fb81c0d7284381c0d4287b81c0d228b381c0d028e381c0ce290b81c0cc293b81c0cb295b81c0ca298381c0c929a381c0c829c381c0c729e381c0c72a0381c0c62a1b81c0c62a3381c0c62a4b81c0c62a6381c0c62a7b81c0c72a8b81c0c72aa381c0c82ab381c0c92ac381c0c92ad381c0ca2adb81c0cc2aeb81c0cd2af381c0ce2af381c0d02afb81c0d22afb81c0d32b0381c0d52b0381c0d72b0381c0d92afb81c0db2afb81c0dd2af3806bae31ae39c6b6ec1acbc06aef51aabec6a5001a7c186970d1a345467d1f1000076b81c0d427ab81c0ce27d381c0ca27fb81c0c7281b81c0c5283381c0c3285381c0c1287381c0c0288b81c0be28ab81c0bd28cb81c0bb28eb81c0ba290b81c0b8292b81c0b7295381c0b5297b81c0b429a381c0b229cb81c0b129fb81c0af2a2381c0ae2a5381c0ac2a7b81c0aa2aa381c0a92acb81c0a72af381c0a52b1381c0a42b2b81c0a32b4b81c0a22b6381c0a12b7b81c0a12b9381c0a02bab81c0a02bc381c0a02bdb81c0a02beb81c0a12c0381c0a22c1381c0a32c2381c0a42c3381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 12769 :=
  Segment.checked (readColumns 128 0x232e0700e0a2ce0700d8a28e0700d0a22e0700cca1ae0702251231385381c088440c0e0ae070221102f380b81c0b45a21d0e2e47db81c0b45a21d0e2d47ab81c0d56ab2994b359a190c2c676381c0dc670acda62b1700a85cce0700a89d8e0700a89e2e0700a89eae0700a89f4e0700ac9fce0700aca04e0700b0a0ae0700b0a12e0700b4a18e0700b8a1ee0700bca22e0700c4a26e0700c8a2ae0700d0a2ce0700d4a30e0700dca32e0700e4a34e0700eca34e0700f8a36e070100a36e070108a36e070114a34e070120a34e070128a32e070138a2ee070144a2ce070150a28e070160a24e07016ca20e07017ca1ce07018ca18e07019ca14e0701b0a12e0701c0a0ee0701d4a0ae0701e4a08e0701f8a04e07020ca02e0702249fee0702389fce07024c9f8e0702649f6e07027c9f2e0702949eee0702ac9eae0702c49e6e0702e49e0e0703049d6e07032c800000000000000000000000000000186b6167ab85aeaa16eaa05c0a7171b81c0a6272b81c0a6273381c0a6274381c0a7274b81c0a8275381c0aa275381c0ab275b81c0ad275b81c0b0275b81c0b3275381c0b6274b81c0ba274381c0be273b81c0c3272b81c0c9271b81c0d027037041f8f2180394604e0181b81c0dc282381c0d9282b81c0d5283381c0d2283381c0cf283b81c0cc283b81c0c9284381c0c7284381c0c4284381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨112,116,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 14215 :=
  Segment.checked (readColumns 128 0x20ae070304a0ae0702f8a08e0702f0a08e0702e8a08e0702e0a06e0702d8a06e0702d0a04e0702c8a02e0702c0a02e0702b8a00e0702b09fee0702a89fce0702a09fae07029c9f8e0702989f4e0702909f2e07028c9f0e0702889ece0702809eae07027c9e6e0702789e2e0702789dee0702749dce0702709d8e07026c9d4e07026c9cee0702689cae0702689c4e0702689c09a16ea685b49b16b26c5a49c16627058a9d15f2785d6e07037164a237d381c0d6282381c0d3286381c0d0289b81c0ce28cb81c0cc28fb81c0c9292b81c0c7295381c0c6297381c0c4299b81c0c329bb81c0c229db81c0c129fb81c0c02a1381c0bf2a3381c0bf2a4b81c0bf2a6381c0bf2a7b81c0bf2a9381c0c02aa381c0c02ab381c0c12acb81c0c22adb81c0c32aeb81c0c42af381c0c52b0381c0c72b0b81c0c82b1381c0ca2b1381c0cc2b1b81c0ce2b1b81c0d02b2381c0d22b2381c0d42b2381c0d62b1b81c0d92b1b81c0db2b1381c0dd2b0b806c0e41afba46baed1adbc86b2f71abbf06a9021a8c2069b0e1a44586831f1072b81c0db278b81c0cf27bb81c0c927e381c0c5280381c0c2282381c0c0283b81c0be285b81c0bd287381c0bb288b81c0ba28ab81c0b928c381c0b828e381c0b7290381c0b5292381c0b4294381c0b3296b81c0b2299381c0b129c381c0b029f381c0af2a2381c0ae2a5381c0ac2a7b81c0ab2aa381c0aa2acb81c0a82aeb81c0a72b0b81c0a62b2b81c0a52b4381c0a42b6381c0a32b7b81c0a22b9381c0a22bab81c0a12bc381c0a12bd381c0a12beb81c0a12bfb81c0a22c1381c0a32c2381c0a42c3381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 12868 :=
  Segment.checked (readColumns 128 0x232e0700e0a2ee0700d8a28e0700d4a22e0700cca1ce0702251232385381c088440c0e0ce070221102f380b81c087438b8df8e0702d16887438b51eae07032994b359a190c2c576381c0db690b0db02b171b81c02b275381c02b277b81c02a27a381c02a27c381c02b27e381c02b280381c02b282381c02c284381c02c285b81c02d287381c02e288b81c02f28a381c03028bb81c03228d381c03328db81c03528eb81c03728f381c03928fb81c03b290381c03d290b81c03f290b81c042290b81c044290b81c047290381c04a28fb81c04d28f381c05028e381c05328d381c05728cb81c05a28b381c05e28a381c062289381c066288381c06a287381c06e286381c073285381c078284381c07c283381c081282381c086281b81c08c280b81c09127fb81c09727eb81c09d27db81c0a327cb81c0a927bb81c0b027ab81c0b7279381c0c0276b81c0cb20000000000000000000000000000000066ac45aaad16daac5c0aa171381c0a9272381c0a9272b81c0a9273381c0aa273b81c0ab274381c0ad274b81c0af274b81c0b1274b81c0b4274b81c0b7274b81c0bb274381c0bf273b81c0c4273381c0c9272381c0d02703705eef517e3a05fce2180381c0de280b81c0dc281381c0d9281381c0d6281b81c0d3282381c0d0282381c0cd282381c0cb282b81c0c8282b81c0c6282b81c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨116,120,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 14220 :=
  Segment.checked (readColumns 128 0x208e070304a08e0702fca08e0702f4a06e0702eca06e0702e0a06e0702d8a04e0702d0a04e0702c8a02e0702c0a00e0702b8a00e0702b09fee0702ac9fce0702a49fae07029c9f8e0702989f4e0702909f2e07028c9f0e0702889ece0702849eae07027c9e6e0702789e4e0702789e0e0702749dce0702709d8e07026c9d4e07026c9d0e0702689cce0702689c6e0702689c09a16f2685b69a16ba685a69b16726c5909c1602745709f17ab81c0d8280381c0d4284b81c0d1288381c0cf28bb81c0cc28eb81c0ca291b81c0c8294381c0c6296b81c0c4298b81c0c329b381c0c229d381c0c129f381c0c02a0b81c0bf2a2b81c0bf2a4381c0be2a5b81c0be2a7381c0bf2a8b81c0bf2aa381c0bf2ab381c0c02ac381c0c12adb81c0c22aeb81c0c32af381c0c42b0381c0c52b0b81c0c72b1381c0c92b1b81c0ca2b2381c0cc2b2381c0ce2b2b81c0d02b2b81c0d22b2b81c0d42b2b81c0d72b2381c0d92b2381c0dc2b1b81c0de2b13846c2e51afba86bcee1ae3cc6b4f81abbf46a9031a8c2469b101a4460683211076b81c0d227a381c0cb27d381c0c627f381c0c3281381c0c1282b81c0bf284b81c0bd286381c0bb287b81c0ba289b81c0b928b381c0b828cb81c0b728eb81c0b6290b81c0b5292b81c0b4294b81c0b2297381c0b129a381c0b029cb81c0af2a0381c0ae2a3381c0ad2a6381c0ab2a8b81c0aa2ab381c0a92adb81c0a72afb81c0a62b1b81c0a52b3381c0a42b5381c0a32b6b81c0a22b8381c0a22b9b81c0a12bb381c0a12bcb81c0a12bdb81c0a12bf381c0a22c0381c0a22c1381c0a32c2381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 12870 :=
  Segment.checked (readColumns 128 0x8d381c03a28c381c03828ab81c036289381c034287b81c08a450cce18e0702251231384381c088440c0e06e070221102f37f381c0b45a21d0e2e47c381c0ca652d16887438b55e0e07035da42c372381a82c2700ac5cee0700ac9d8e0700ac9e2e0700ac9ece0700ac9f4e0700ac9fce0700aca04e0700b0a0ce0700b0a12e0700b4a18e0700b8a20e0700bca26e0700c0a2ae0700c4a30e0700cca36e0700d0a38e0700d8a3ce0700e0a3ee0700e8a40e0700f0a40e0700f8a42e070104a42e07010ca42e070118a42e070120a40e07012ca3ee070138a3ae070148a36e070154a34e070164a30e070170a2ae070180a26e070190a22e0701a0a1ee0701b0a1ae0701c4a16e0701d8a12e0701e8a0ee0701fca0ae070210a06e070224a02e07023ca00e0702509fce0702689f8e0702809f4e0702989f0e0702b49ece0702d09e6e0702f09dee0703189cee0703508000000000000000000000000000000019cb316b2b85b8ac1702ac5c4e0702ac9c8e0702ac9cae0702ac9cce0702b09cee0702b49d0e0702bc9d2e0702c49d2e0702d09d2e0702dc9d2e0702e89d0e0702f89cee0703089cce07031c9c8e0703349c4e07035881f4ec17eb905fce017fb81c0dd280381c0da280b81c0d7281381c0d4281b81c0d1281b81c0ce282381c0cc282381c0c9282381c0c6282381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨120,128,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13687 :=
  Segment.checked (readColumns 128 0x216e0702f8a16e0702eca16e0702e4a14e0702d8a14e0702d0a12e0702c8a12e0702c0a10e0702b8a10e0702b0a0ee0702a8a0ce0702a0a0ce070298a0ae070290a08e070288a04e070284a02e0702809fee0702789fce0702749f8e0702709f4e07026c9f2e0702689eee0702649eae0702609e6e0702609e0e07025c9dce07025c9d6e07025c9d2e07025c9cce07025c9c6e0702609c09816ea645b29916a26859c9b16327057c9e15b2805cce017bb81c0da280b81c0d6284b81c0d4288381c0d128b381c0cf28e381c0cd291381c0cb293b81c0ca295b81c0c8298381c0c729a381c0c629c381c0c529e381c0c429fb81c0c42a1b81c0c32a3381c0c32a4b81c0c32a6381c0c42a7381c0c42a8b81c0c42a9b81c0c52aab81c0c62abb81c0c72acb81c0c82adb81c0c92ae381c0cb2aeb81c0cc2af381c0ce2afb81c0d02afb81c0d12afb81c0d32b0381c0d52afb81c0d72afb81c0d92afb81c0db2af381c0dd2aeb806b8e31adba06b2ec1abbc46aaf61a9bf06a1011a6c206910f1a1c5c67522100077381c0d327a381c0ce27cb81c0ca27eb81c0c8280b81c0c6282b81c0c4284381c0c2285b81c0c1287b81c0c0289381c0be28b381c0bd28d381c0bb28f381c0ba291381c0b8293381c0b7295b81c0b5298381c0b329b381c0b229db81c0b02a0b81c0af2a3b81c0ad2a6381c0ab2a8b81c0a92ab381c0a72adb81c0a52afb81c0a42b1381c0a22b3381c0a12b4b81c0a12b6381c0a02b7b81c09f2b9381c09f2bab81c09f2bbb81c0a02bd381c0a02be381c0a12bfb81c0a22c0b81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 12729 :=
  Segment.checked (readColumns 128 0x8db81c03d28cb81c03b28b381c03a289b81c038288381c08b458d8e1ae07022d1635384b81c08a450d0e0ae0702251232380381c0b55aa25123147d381c0ca652d16888440c15e6e0703559e2f375381c0de678bcdaa2e1700b85cee0700b89d8e0700b49e2e0700b89ece0700b89f4e0700b89fce0700b8a04e0700bca0ce0700c0a12e0700c0a18e0700c4a20e0700cca24e0700d0a28e0700d4a2ce0700dca30e0700e4a34e0700e8a36e0700f0a38e0700f8a3ae070104a3ae07010ca3ce070114a3ce070120a3ae07012ca3ae070134a38e070140a34e070150a30e07015ca2ce070168a28e070178a24e070188a20e070198a1ae0701a8a16e0701b8a12e0701cca0ee0701dca0ae0701f0a06e070204a02e070218a00e07022c9fce0702409f8e0702549f4e07026c9f2e0702849eee07029c9eae0702b49e6e0702d09e2e0702ec9dce07030c9d2e0703388000000000000000000000000000000190b8169ac45b4ae16fab05c4e0702ac9c8e0702a89cae0702a89cee0702ac9d0e0702b09d2e0702b49d4e0702bc9d4e0702c09d6e0702cc9d6e0702d89d4e0702e49d2e0702f09d0e0703049cce0703149c8e07032c9c4e07034c8200f31813a4608e0182b81c0dc283381c0d9283b81c0d5284381c0d2284b81c0cf285381c0cc285381c0c9285381c0c6285b81c0c3285b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨120,128,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13827 :=
  Segment.checked (readColumns 128 0x82b81c0c2282b81c0bf282b81c0bd282b81c0ba282b81c0b8282b81c0b6282381c0b3282381c0b1282381c0af281b81c0ad281b81c0ab281381c0a9281381c0a7280381c0a527fb81c0a427f381c0a227eb81c0a127e381c09f27d381c09e27cb81c09d27bb81c09c27ab81c09b279b81c09a278b81c099277b81c098276b81c098275b81c097274b81c097273381c097272381c09627025c5bc9716d25c5aa98168260590991602685729b1733815aa127bb81c0da280b81c0d6284b81c0d3288b81c0d128bb81c0ce28eb81c0cc291b81c0ca294381c0c8296381c0c6298b81c0c429ab81c0c329cb81c0c229eb81c0c12a0b81c0c02a2381c0bf2a3b81c0bf2a5b81c0bf2a6b81c0bf2a8381c0bf2a9b81c0c02aab81c0c02abb81c0c12ad381c0c22ae381c0c32aeb81c0c42afb81c0c62b0381c0c72b0b81c0c92b1381c0cb2b1381c0cd2b1b81c0cf2b1b81c0d12b1b81c0d32b1b81c0d52b1b81c0d72b1381c0d92b1381c0dc2b0b81c0de2b03846bee51aeba86b8ee1ad3cc6b0f91aabf86a5041a7c2c695121a2c6867b241076b81c0d2279b81c0cc27bb81c0c827db81c0c527fb81c0c3281381c0c1282b81c0c0284b81c0bf286381c0bd287b81c0bc289381c0bb28ab81c0ba28c381c0b928e381c0b8290381c0b7292381c0b6294b81c0b5297381c0b3299b81c0b229d381c0b12a0381c0b02a3b81c0af2a6b81c0ad2a9381c0ac2abb81c0aa2adb81c0a92afb81c0a82b1b81c0a72b3381c0a62b4b81c0a62b6381c0a52b7b81c0a42b9381c0a42bab81c0a42bbb81c0a42bd381c0a52be381c0a62bfb81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 12367 :=
  Segment.checked (readColumns 128 0x230e0700fca2ce0700f4a28e0700eca22e0700e8a1ce0702311838385b81c08c460dce10e07022d1635381b81c08a450d0dfee0702d56a8a450cd1f2e07032d96b55aa251232579b81c0d6670c4dd4e0703799c3036a8bc5c02f173b81c02f276381c02e278b81c02e27ab81c02e27cb81c02f27eb81c02f280b81c030282b81c030284381c031285b81c032287381c033288b81c03428a381c03528bb81c03728cb81c03828db81c03a28eb81c03c28f381c03e28fb81c040290381c042290381c045290b81c047290b81c04a290b81c04d290381c05028f381c05328e381c05628d381c05a28c381c05d28b381c061289b81c065288b81c069287381c06d286381c071285381c076283b81c07a282b81c07f281b81c084280b81c08927fb81c08f27eb81c09427db81c09a27cb81c09f27bb81c0a527ab81c0ac279b81c0b3278b81c0ba276b81c0c3274381c0ce20000000000000000000000000000000000682dc5b0b316f2c45c0b0171381c0b0272381c0b0272b81c0b1273381c0b2273381c0b4273b81c0b6273b81c0b8273b81c0bb273b81c0be273381c0c2272b81c0c7272381c0cc271381c0d320007bb985f6e017eb81c0dd27fb81c0d9280381c0d6280b81c0d3281381c0d0281b81c0cd282381c0ca282381c0c7282b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨120,128,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13460 :=
  Segment.checked (readColumns 128 0x20ce070300a0ce0702f8a0ce0702f0a0ce0702e4a0ae0702dca0ae0702d4a08e0702cca08e0702c4a06e0702bca04e0702b4a04e0702aca02e0702a4a00e07029c9fee0702989fae0702949f8e07028c9f6e0702889f2e0702849eee0702809ece07027c9e8e0702789e4e0702749e0e0702749dce0702709d8e0702709d4e0702709cee0702709c8e0702709c4e0702709be9d16da745b09e169a7c59ca0163a8857ca5158aac41cce017bb81c0d9280b81c0d6285381c0d3288b81c0d128c381c0cf28eb81c0cd291b81c0cc294381c0ca296b81c0c9298b81c0c829b381c0c729d381c0c629f381c0c62a0b81c0c52a2b81c0c52a4381c0c52a5b81c0c52a7381c0c52a8381c0c52a9b81c0c62aab81c0c72ac381c0c72ad381c0c82ae381c0c92aeb81c0ca2afb81c0cc2b0381c0cd2b0381c0cf2b0b81c0d02b1381c0d22b1381c0d42b1381c0d62b1381c0d82b1381c0da2b0b81c0dc2b0b81c0de2b03846bee51aeba46b8ee1ad3cc6b0f81ab3f46a7031a7c24697101a346067d23100077b81c0d227ab81c0cd27d381c0c927f381c0c7281381c0c4283381c0c2284b81c0c1286b81c0bf288381c0be28a381c0bc28bb81c0bb28db81c0b928fb81c0b8291b81c0b6294381c0b5296b81c0b3299381c0b229bb81c0b029eb81c0af2a1b81c0ad2a4381c0ac2a7381c0aa2a9b81c0a82ac381c0a72aeb81c0a52b0b81c0a42b2381c0a32b4381c0a22b5b81c0a12b7381c0a12b8b81c0a02ba381c0a02bbb81c0a02bd381c0a12be381c0a12bfb81c0a22c0b81c0a32c1b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12739 :=
  Segment.checked (readColumns 128 0x8d381c03b28c381c03928b381c037289b81c035288381c08a450d0e1ae0702251232384b81c089448c4e0ae070221102f380381c0b45a21d0e2e47d381c0ca652d16887438b55e6e0703599a2d375381c0de670b0daa2b1700ac5cee0700ac9d8e0700ac9e2e0700ac9eae0700ac9f4e0700ac9fce0700aca02e0700b0a0ae0700b4a10e0700b8a18e0700bca1ee0700c0a22e0700c4a26e0700c8a2ae0700d0a2ee0700d8a30e0700e0a32e0700e8a34e0700f0a36e0700f8a36e070100a36e07010ca36e070114a36e070120a34e07012ca32e070138a30e070144a2ce070154a28e070160a24e070170a20e070180a1ce070190a18e0701a0a14e0701b0a12e0701c4a0ee0701d4a0ae0701e8a06e0701fca04e070210a00e0702249fee0702389fae0702509f8e0702649f4e07027c9f0e0702949eee0702b09eae0702c89e4e0702e89dee0703089d4e070338800000000000000000000000000000018ab8168ac05b0ad16f2ac5c0aa171b81c0a9272b81c0a9273381c0aa274381c0ab274b81c0ac274b81c0ae275381c0b0275381c0b2275381c0b5275381c0b8274b81c0bc274381c0c0273381c0c5272381c0cb271381c0d22007e3b85fee3180381c0de281381c0db281b81c0d7282381c0d4282b81c0d1282b81c0ce283381c0cb283381c0c8283381c0c6283381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)

def b16 : Box := ⟨120,124,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 128 14230 :=
  Segment.checked (readColumns 128 0x81b81c0c2281b81c0c0281b81c0be281b81c0bb281381c0b9281381c0b7281381c0b5280b81c0b3280b81c0b1280381c0af27fb81c0ad27fb81c0ab27f381c0a927eb81c0a827e381c0a627d381c0a527cb81c0a327c381c0a227b381c0a127ab81c0a0279b81c09f279381c09e278381c09d277381c09c276381c09b275381c09b274381c09a273381c09a272381c099271381c09926fa645b89916ca685aa9a16826c5949b161a705789d177b81c0da57a88df8e070354a0ce070348a1ce07033ca2ae070334a36e07032ca42e070324a4ce07031ca56e070314a60e07030ca68e070308a72e070304a7ae070300a80e0702fca88e0702f8a8ee0702f8a96e0702f8a9ce0702f8aa2e0702f8aa6e0702f8aace0702fcab0e070300ab4e070304ab8e070308abce07030cac0e070310ac2e070318ac6e07031cac6e070324ac8e07032cacae070334acae07033cacce070344acce07034cacce070354acae07035cacae070368ac8e070370ac8e01b1b886c2e61b03ac6bcef1ae3d06b4f91ac3fc6ab041a8c2c69b121a446468323174b81c0d6279381c0cd27bb81c0c827e381c0c4280381c0c1281b81c0bf283b81c0bd285381c0bc286b81c0ba288b81c0b928a381c0b828bb81c0b728d381c0b628f381c0b5291381c0b4293381c0b3295b81c0b2298381c0b129ab81c0b029db81c0ae2a1381c0ad2a4381c0ac2a7381c0ab2a9b81c0a92ac381c0a82aeb81c0a72b0381c0a62b2381c0a52b4381c0a42b5b81c0a32b7381c0a22b8b81c0a22ba381c0a12bbb81c0a12bcb81c0a12be381c0a12bf381c0a22c0b81c0a32c1b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c128 : Segment b16 128 256 12854 :=
  Segment.checked (readColumns 128 0x234e0700eca30e0700e4a2ce0700dca26e0700d8a20e0702291434386b81c08a450cce12e0702251231382b81c088440c0e00e0702d16888440bd1f6e0702d16887438b91e8e070355aaca652d16887438b59d4e070375a42c36d0b05c8e0700ac9d4e0700ac9dee0700ac9e8e0700ac9f0e0700ac9f8e0700aca00e0700b0a08e0700b0a0ee0700b4a16e0700b8a1ce0700bca22e0700c0a28e0700c4a2ce0700c8a32e0700d0a36e0700d4a3ae0700dca3ce0700e4a3ee0700eca40e0700f4a42e070100a42e070108a42e070114a42e07011ca42e070128a40e070134a3ce070140a38e070150a36e07015ca32e07016ca2ee070178a28e070188a24e070198a20e0701aca1ce0701bca18e0701cca14e0701e0a10e0701f4a0ce070208a08e07021ca04e070230a00e0702489fee0702609fae0702749f6e0702909f2e0702a89eee0702c49e8e0702e49e2e0703089d6e07033480000000000000000000000000000000019eb416bac05baae1702b45c4e0702b09c8e0702b09cae0702b49cce0702b89cee0702bc9d0e0702c49d0e0702cc9d2e0702d89d0e0702e49d0e0702f49cee0703049cce0703149cae07032c9c6e07034881eef117db985fae117f381c0de27fb81c0db280381c0d8280b81c0d5281381c0d2281381c0cf281b81c0cd281b81c0ca281b81c0c7281b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish (Segment.join b16c0 b16c128 (by decide) (by decide)) (by decide)

def b17 : Box := ⟨124,128,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 128 14230 :=
  Segment.checked (readColumns 128 0x81b81c0c3281381c0c1281381c0be281381c0bc281381c0ba280b81c0b8280b81c0b6280b81c0b3280381c0b1280381c0af27fb81c0ae27f381c0ac27eb81c0aa27e381c0a827db81c0a727d381c0a527cb81c0a427c381c0a227b381c0a127ab81c0a027a381c09f279381c09e278381c09d277b81c09c276b81c09b275b81c09a274b81c09a273b81c099272b81c099271381c0992702645ba9916d2645ac9916926859a9a16326c57e9c173381c0de5aa78df0e07035ca04e07034ca16e070340a24e070338a32e07032ca3ee070324a48e07031ca52e070314a5ce070310a66e070308a6ee070304a76e070300a7ee0702fca86e0702f8a8ee0702f8a94e0702f4a9ae0702f4aa0e0702f4aa6e0702f8aaae0702f8ab0e0702fcab4e070300ab8e070300abce070308ac0e07030cac4e070310ac6e070318ac8e070320acae070324acce07032cacce070334acee07033cacee070344acee07034cacee070358acce070360acce070368acae070374ac8e01b1b8c6c4e81b0bb06bef11aebd46b6fb1ac4006ab061a943069d131a446c68126177b81c0d027ab81c0ca27d381c0c527f381c0c2280b81c0c0282b81c0be284381c0bc285b81c0bb287381c0b9289381c0b828ab81c0b728c381c0b628db81c0b528fb81c0b4291b81c0b3293b81c0b2296381c0b1298b81c0b029bb81c0af29eb81c0ae2a2381c0ac2a5381c0ab2a8381c0aa2aab81c0a92ad381c0a72af381c0a62b1381c0a52b2b81c0a42b4b81c0a32b6381c0a32b7b81c0a22b9381c0a22bab81c0a12bc381c0a12bd381c0a12beb81c0a22bfb81c0a32c1381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c128 : Segment b17 128 256 12846 :=
  Segment.checked (readColumns 128 0x8db81c03c28cb81c03a28bb81c03928a381c037289381c08b458d4e1ee0702291434385b81c089448c8e0ee0702251231381381c0b45a221103047eb81c0b45a221102f47bb81c0ca652d16887438b95dee070369a02d36a8b05c02c173b81c02c276b81c02b279381c02b27b381c02b27d381c02c27f381c02c281381c02c282b81c02d284b81c02e286381c02e287b81c02f289381c03128ab81c03228bb81c03328d381c03528e381c03628f381c03828fb81c03a290381c03c290b81c03f290b81c041290b81c043290b81c046290b81c049290381c04c28fb81c04f28eb81c05228e381c05628d381c05928c381c05d28b381c061289b81c065288b81c069287b81c06d286b81c071285b81c076284b81c07b283b81c080282b81c085281b81c08a280b81c08f27fb81c09527eb81c09b27e381c0a127d381c0a727c381c0ae27ab81c0b6279381c0be277381c0c8272381c0d92000000000000000000000000000000000682d45b0b116eabc5c0ae171b81c0ae272381c0ae272b81c0af273381c0b0273b81c0b1274381c0b3274381c0b6274381c0b9274381c0bc273b81c0c0273b81c0c4272b81c0c9272381c0cf27036441f2e917db885fae017f381c0dc27fb81c0d9280381c0d6280b81c0d3280b81c0d0281381c0cd281381c0cb281381c0c8281b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish (Segment.join b17c0 b17c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨112,128,224,256,77824,98304⟩ := (cutF 88064 (cutA 120 (cutF 82944 (cutB 240 b0_ok b1_ok) (cutB 240 b2_ok b3_ok)) (cutF 82944 (cutB 240 b4_ok b5_ok) (cutB 240 b6_ok b7_ok))) (cutA 120 (cutF 93184 (cutB 240 b8_ok b9_ok) (cutB 240 b10_ok (cutA 116 b11_ok b12_ok))) (cutF 93184 (cutB 240 b13_ok b14_ok) (cutB 240 b15_ok (cutA 124 b16_ok b17_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
