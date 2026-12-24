import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
def b0 : Box := ⟨208,216,160,176,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14725 :=
  Segment.checked (readColumns 128 0x8c381c0c828c381c0c428c381c0c128cb81c0bd28cb81c0ba28cb81c0b728cb81c0b328c381c0b028c381c0ad28c381c0ab28c381c0a828bb81c0a528bb81c0a328b381c0a028b381c09e28ab81c09c28a381c09928a381c097289b81c095289381c093288b81c091287b81c090287381c08e286381c08d285381c08b284b81c08a283b81c089282b81c088281b81c087280b81c08627f381c08527e381c08527cb81c08427bb81c08427a381c084278b81c084277381c084275b81c084274381c084272b81c085271381c08526f2185b287169a1c59688161a245788b175381c0de59238df0e0703654c94380b81c0d6284b81c0d3287b81c0d128ab81c0ce28db81c0cc290381c0ca292b81c0c9295381c0c7297381c0c6299381c0c529b381c0c429d381c0c329eb81c0c32a0b81c0c32a2381c0c32a3b81c0c32a5381c0c32a6381c0c42a7b81c0c52a8b81c0c52a9b81c0c62aab81c0c72abb81c0c82acb81c0ca2ad381c0cb2ae381c0cd2ae381c0ce2aeb81c0d02af381c0d22af381c0d32afb81c0d52afb81c0d62afb81c0d82af381c0da2af381c0db2aeb81c0dd2ae381c0de2adb806b4e41ac3a130952abbb5468b2aabc950862a93dd58822a7bf55c802a6411607d2a442d627b2a1c4d627929ec7162772581d85c8e0703795875376381c0d7539d4de2e070351467537a381c0d24f1d0df0e070341347537db81c0ce4b9d4dfce0703352675380b81c0cb481d8e0ae0703251a77384381c0c7449e0e16e0703110c7a387381c0c2288b81c0bf28ab81c0bc28c381c0b928e381c0b5290381c0b0292b81c0ab294b81c0a5297381c09a29a381c0b359a14e72e0702c5628239fb81c0812a2381c0812a4b81c0812a7381c0812a9381c0832aab81c0852acb81c0862ae381c0882) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13550 :=
  Segment.checked (readColumns 128 0x9bb81c06129ab81c05e299b81c05b298381c058297381c056296381c053295381c051293b81c04f292b81c04c291381c0954a928e3ee070251284838db81c09349918e30e07024d264538a381c0924910ce20e0702452242386381c0b85c2412040483b81c0b85c241203f480b81c0cc662e1708f478f95f6e0703498c3d379b81c0d9638f0dd0e0658ec9a63a16f8e85cae0700e89d4e0700e89dce0700e89e6e0700e89eee0700e89f6e0700e89fee0700eca04e0700eca0ce0700f0a12e0700f4a16e0700f8a1ce0700fca20e070104a26e070108a28e070110a2ce070114a30e07011ca32e070124a34e07012ca36e070134a38e070140a38e070148a38e070150a38e07015ca36e070168a34e070174a30e070180a2ae070190a26e07019ca20e0701aca1ae0701bca16e0701c8a10e0701d8a0ae0701eca06e0701fca00e07020c9fce0702209f8e0702349f4e0702489f0e07025c9ece0702709e8e0702849e6e07029c9e2e0702b49e0e0702cc9dce0702e49d8e0703009d4e0703209cae07034c8000000000000000000000000000000001a6c616f2f85c6e0702ec9cce0702e49d4e0702e09d8e0702e09dee0702e09e4e0702e09e8e0702e49ece0702ec9f2e0702f09f6e0702fc9fce070304a06e070310a10e07031ca18e07032ca1ef77bb81c0d03893adc8e07035ce28e818ab81c0de28b381c0d628bb81c0d128c381c0cc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨208,216,176,192,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14103 :=
  Segment.checked (readColumns 128 0x224e070328a26e070318a26e070308a26e0702fca26e0702f0a28e0702e4a28e0702d8a28e0702cca28e0702c0a28e0702b4a28e0702a8a26e0702a0a26e070294a26e070288a24e070280a24e070278a22e07026ca22e070264a20e07025ca1ee070254a1ce07024ca1ae070244a18e070240a14e070238a12e070234a0ee07022ca0ae070228a06e070224a04e070220a00e07021c9fae0702189f6e0702149f2e0702149eee0702109e8e07020c9e4e07020c9dee07020c9d8e07020c9d2e07020c9cce07020c9c4e0702109be8416d2105aa85166a1858a8615f21c5d4e070379688a37c381c0d955234e02e0703593e95384b81c0d3288381c0d028b381c0cd28e381c0cb290b81c0c9293381c0c7295b81c0c5297b81c0c3299b81c0c229bb81c0c129db81c0c029fb81c0bf2a1381c0be2a3381c0be2a4b81c0be2a6381c0be2a7381c0bf2a8b81c0bf2a9b81c0c02ab381c0c12ac381c0c12ad381c0c32ae381c0c42aeb81c0c52af381c0c72afb81c0c92b0381c0cb2b0b81c0cc2b1381c0ce2b1381c0d02b1381c0d22b1b81c0d32b1381c0d52b1381c0d72b1381c0d92b0b81c0db2b0381c0dc2afb81c0de2af3806bae51adba46b2ee1abbcc6aaf91a93fc69f051a5c31388b2a3c4d3c872a0475c6e0703753c85475b81c0d64ca18ddee0703492687379b81c0d027b381c0ce27cb81c0cd27e381c0cb27f381c0ca280b81c0c8282381c0c7283b81c0c5285381c0c3286381c0c1287b81c0bf289b81c0bc28b381c0b928cb81c0b628eb81c0b3290b81c0af293381c0ab295b81c0a6298b81c09f29c381c09829f381c0922a2381c08e2a4b81c08c2a7381c08c2a9381c08d2aab81c08d2acb81c08e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13252 :=
  Segment.checked (readColumns 128 0x262e070190a5ee070184a5ce070178a58e07016ca54e070164a52e070158a4ee07014ca48e0702653251391381c0984c13ce3ee0702592c4c38eb81c0954a928e34e070251284838b381c0944a11ce26e07024d2645387b81c0b95ca492443485b81c0b95ca452242483381c0b85c2412040480b81c0cc662e17090480fd5f4e07034d8a3e379b81c0d9630f4dd0e0658f09a63b16f8ec5cae0700ec9d2e0700e89dce0700e89e4e0700e89ece0700e89f4e0700ec9fce0700eca04e0700f0a0ae0700f0a10e0700f4a18e0700f8a1ee0700fca24e070100a28e070108a2ce07010ca30e070114a34e07011ca36e070120a3ae070128a3ce070134a3ee07013ca3ee070144a40e070150a40e070158a40e070164a3ce070170a3ae07017ca34e07018ca30e070198a2ae0701a8a24e0701b4a1ee0701c4a18e0701d4a12e0701e4a0ce0701f4a08e070208a02e07021c9fce07022c9f8e0702409f4e0702549eee0702689eae0702809e6e0702989e4e0702ac9e0e0702c89dce0702e09d8e0703009d2e0703209cae07034c8000000000000000000000000000000000001b4c61703045c8e0702fc9cee0702f89d4e0702f49d8e0702f89dce0702f89e0e0703009e4e0703049e8e07030c9ece0703189f4e070324a06e070330a0ef379b81c0d1385bb1c6e07035ce1ce8187b81c0de288381c0d7288b81c0d2289381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨208,216,160,176,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14639 :=
  Segment.checked (readColumns 128 0x8ab81c0c928ab81c0c528ab81c0c128ab81c0be28ab81c0bb28ab81c0b728ab81c0b428a381c0b128a381c0af28a381c0ac28a381c0a9289b81c0a7289b81c0a4289381c0a2289381c09f288b81c09d288381c09b287b81c099287381c097286b81c095286381c093285b81c092284b81c090284381c08f283381c08e282381c08d281381c08c280381c08b27f381c08a27e381c08927d381c08827c381c08827ab81c087279381c087277b81c087276b81c087275381c087273b81c088272381c0882702245ba8916ca285a68b166a3058a8e15ea3c56c91175b81c0dd54a5cdf0e070360a04e070354a14e07034ca22e070340a2ee070338a38e070330a44e07032ca4ee070324a56e070320a60e07031ca68e070318a70e070314a78e070314a80e070314a86e070310a8ce070314a92e070314a98e070314a9ee070318aa4e070318aa8e07031caace070320ab2e070324ab6e070328ab8e07032cabce070334abee070338ac0e070340ac2e070344ac2e07034cac4e070350ac4e070358ac4e07035cac4e070364ac4e070368ac4e070370ac2e070374ac0e01afb846bce550220abaea52a10ab6ee54a00ab2f3561f4aaef8579ecaa8fe581e4aa304589dca9d0b591d4a9312589d0a891a589c8a7726581c49c8e0703795671376b81c0d6531c0de4e07034d427037ab81c0d14e9c0df2e07033d327137e381c0cd4a9c4e00e07032d2272381b81c0c9469cce0ce07031d1274384b81c0c5431d8e18e07030d0279387b81c0c0289b81c0be28b381c0bb28cb81c0b828eb81c0b4290b81c0b0292b81c0ac295381c0a7297381c0a129a381c09829d381c08c2a0381c0862a2b81c0842a5b81c0832a8381c0832aa381c0852abb81c0862adb81c0872af381c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13576 :=
  Segment.checked (readColumns 128 0x9b381c05f29a381c05c299381c059298381c056297381c053296381c051295381c04e293b81c0964b130e4ae0702552a4a391381c0944a11ce3ee07024d264538e381c09249110e30e070245224238a381c09048100e20e0702e17090480fd218e0702e1708f478f520ee0702dd6e8e470f1204e07033198c2612dd6e8e470ed9f6e07034d863a379b81c0d9628e4dd0e0650e09a43716f0dc5c8e0700d89d2e0700d89dae0700d89e4e0700d89ece0700dc9f4e0700dc9fce0700dca02e0700e0a08e0700e4a0ee0700e8a14e0700eca1ae0700f0a1ee0700f4a22e0700fca26e070100a28e070108a2ce070110a2ee070118a30e070120a30e070128a32e070130a32e07013ca32e070144a32e070150a2ee07015ca2ce070168a26e070174a22e070184a1ee070190a1ae0701a0a14e0701b0a10e0701c0a0ce0701d0a06e0701e0a02e0701f09fee0702049fae0702189f6e07022c9f4e0702409f0e0702549ece0702689eae07027c9e8e0702949e4e0702ac9e2e0702c49dee0702e09dae0702fc9d6e0703209cce07034c80000000000000000000000000000000001b2c11702f05c8e0702e89d0e0702e49d6e0702e09dae0702e09e0e0702e09e4e0702e49e8e0702ec9ece0702f09f0e0702f89f6e0703049fce070310a06e07031ca10e07032ca18f67b381c0d0387bb1c8e07035ce22e8189381c0de289b81c0d728a381c0d128a381c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨208,216,176,192,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14002 :=
  Segment.checked (readColumns 128 0x87b81c0ca287b81c0c7287b81c0c3287b81c0c0287b81c0bd288381c0ba288381c0b7288381c0b4288381c0b1288381c0ae287b81c0ab287b81c0a9287b81c0a6287b81c0a4287381c0a2287381c09f286b81c09d286381c09b285b81c099285b81c097285381c095284b81c093283b81c092283381c091282381c08f281381c08e280b81c08d27fb81c08c27eb81c08b27db81c08a27cb81c08927bb81c08827ab81c088279381c087278381c087276b81c086275b81c086274381c086272b81c087271381c08726f2205b48816aa2459e8a163a2c57e8c15c2345d6e0703755c9137cb81c0d8281381c0d5285381c0d2288b81c0d028c381c0cd28eb81c0cb291b81c0c9294381c0c8296b81c0c6298b81c0c529ab81c0c329d381c0c229eb81c0c22a0b81c0c12a2b81c0c12a4381c0c02a5b81c0c02a7381c0c12a8b81c0c12aa381c0c12ab381c0c22acb81c0c32adb81c0c42aeb81c0c52afb81c0c62b0381c0c72b1381c0c92b1b81c0ca2b2381c0cc2b2b81c0ce2b2b81c0cf2b3381c0d12b3381c0d32b3381c0d42b3381c0d62b3381c0d82b3381c0d92b2b81c0db2b2381c0dd2b1b806c4e21b0b986beeb1af3c06b8f51acbe9308c2abc013a872aa4193e842a843140812a644d427f2a3475c6e0703753e7e49dcb1d6e070355347e478381c0d14a9fcde8e07033d1e8037bb81c0cd27d381c0cb27eb81c0ca280381c0c8281b81c0c6282b81c0c5284381c0c3285b81c0c1287381c0bf288b81c0bd28a381c0ba28bb81c0b828d381c0b528f381c0b2291381c0ae293381c0ab295b81c0a6298b81c0a229c381c09c29fb81c0972a2b81c0922a5b81c0902a7b81c08f2a9b81c08f2abb81c08f2adb81c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13285 :=
  Segment.checked (readColumns 128 0x98381c062297b81c05f296b81c05c296381c059295381c056294381c09a4d14ce4ce0702653251392381c0974b938e44e0702592c4c38fb81c0954a928e3ae070251284738d381c09349914e2ee0702492444389b81c09148908e1ee0702e1709048101216e0702e17090480fd20ce07033198b85c23d1e3d580b81c0cb620f0df6e07034d843b379b81c0d9628e8dd0e0648e49a43816f0e05c8e0700dc9d0e0700dc9dae0700dc9e2e0700dc9eae0700dc9f2e0700dc9fae0700e0a00e0700e0a08e0700e4a0ee0700e8a14e0700eca1ae0700f0a20e0700f4a24e0700f8a28e070100a2ce070108a30e07010ca32e070114a34e07011ca36e070124a38e070130a38e070138a3ae070144a38e07014ca38e070158a34e070164a30e070170a2ce070180a28e07018ca22e07019ca1ce0701a8a18e0701b8a12e0701c8a0ee0701dca08e0701eca04e070200a00e0702109fce0702249f6e0702389f4e07024c9f0e0702649ece0702789e8e0702909e6e0702a89e2e0702c09dee0702dc9dae0702f89d4e07031c9cce0703488000000000000000000000000000000000001a6ca16fb085c6e0702fc9cce0702f89d0e0702f89d6e0702f89dae0702f89dee0702fc9e0e0703049e4e07030c9e6e0703189eae0703249fae070330a08f2793a5d2e070345210ee71b81c0d7385ba0618e0186b81c0d8287381c0d3287381c0ce2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨216,224,160,176,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14677 :=
  Segment.checked (readColumns 128 0x22ce07032ca2ce07031ca2ee07030ca2ee070300a2ee0702f0a2ee0702e4a2ee0702d8a2ee0702cca2ee0702c0a2ee0702b4a2ee0702a8a2ee07029ca2ce070290a2ce070288a2ae07027ca2ae070274a28e07026ca26e070260a26e070258a24e070250a22e070248a20e070240a1ce07023ca1ae070234a16e070230a14e070228a10e070224a0ce070220a08e07021ca04e070218a00e0702149fce0702109f6e0702109f2e07020c9ece07020c9e6e07020c9e0e0702089dae0702089d4e07020c9cee07020c9c8e07020c9c08416ea105b0851692185948716122057689177381c0dc58230df4e0703614a92381b81c0d5285381c0d2288b81c0d028bb81c0ce28e381c0cb291381c0c9293381c0c8295b81c0c6297b81c0c5299b81c0c429bb81c0c329db81c0c229fb81c0c22a1381c0c12a2b81c0c12a4381c0c22a5b81c0c22a7381c0c22a8381c0c32a9b81c0c42aab81c0c52abb81c0c62acb81c0c72adb81c0c82ae381c0ca2aeb81c0cb2af381c0cd2afb81c0cf2b0381c0d02b0381c0d22b0381c0d42b0381c0d52b0381c0d72b0381c0d82b0381c0da2afb81c0dc2af381c0dd2aeb806b8e11adb986b2ea4d248aaeef51a28aaaf453a14aa6fa55208aa100569fca9b06571f4a930d579eca8915579e4a791f571dc9cce07036d5477376b81c0d6529d8de2e070351427637a381c0d14e9d8deee070341327637db81c0ce4a9d8dfce0703312477380b81c0ca471dce08e0703251679383b81c0c6441e8e14e070311067d386b81c0c2288381c0bf289b81c0bc28bb81c0b928d381c0b528f381c0b1291381c0ac293b81c0a5296381c09b298b81c0b359a18e6ee0702c9648339eb81c0812a1b81c0812a4381c0812a6b81c0822a8b81c0842aa381c0852ac381c0872) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13513 :=
  Segment.checked (readColumns 128 0x9c381c06529b381c06229a381c05f299381c05c298381c05a297381c057295b81c054294b81c052293381c050292381c0974b934e42e0702592c4b38f381c0954a924e36e070251284738bb81c09349918e26e0702492444387b81c0b95ca452242485b81c0b95ca452241483381c0b85c2412040480381c0cc6631d8ec2612e1708f478f9df4e070351883d378b81c0db630f0dc8e0660f09a83b1700ec5cae0700e89d4e0700e89dee0700e89e6e0700e89eee0700ec9f6e0700ec9fee0700eca04e0700f0a0ce0700f4a12e0700f8a18e0700fca1ce070100a22e070104a26e070108a2ae070110a2ee070118a30e070120a34e070128a36e070130a38e070138a38e070140a3ae070148a3ae070154a3ae070160a38e07016ca34e070178a30e070184a2ce070190a28e0701a0a22e0701aca1ce0701bca16e0701cca10e0701dca0ce0701eca06e0701fca00e0702109fce0702249f8e0702349f4e0702489f0e07025c9ece0702749e8e0702889e4e0702a09e2e0702b89dee0702d09dae0702e89d6e0703089d2e0703289c8e07035880000000000000000000000000000000001aac81703045c8e0702f89cee0702f09d4e0702ec9dae0702ec9e0e0702ec9e4e0702f09eae0702f49eee0702fc9f4e0703049fae07030ca02e070318a0ce070324a16e070334a1cf77bb81c0d2388ba9c6e070364e26e518a381c0db28ab81c0d528b381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨216,224,176,192,73728,79872⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14072 :=
  Segment.checked (readColumns 128 0x88381c0cc288381c0c9288b81c0c5288b81c0c2288b81c0be289381c0bb289381c0b8289381c0b5289381c0b2289381c0af289381c0ac289381c0a9289381c0a7289381c0a4289381c0a2288b81c09f288b81c09d288381c09b288381c098287b81c096287381c094286b81c092286381c090285b81c08f284b81c08d284381c08c283381c08b282381c089281381c088280b81c08727fb81c08627eb81c08527d381c08427c381c08427b381c083279b81c082278b81c082277381c082275b81c082274381c082272b81c082271381c08226f20c5b283169a1059884161a1457886177381c0dc59a20df4e070361528c381b81c0d54f24ce16e070348a22e07033ca30e070334a3ae070328a46e070320a4ee070318a58e070310a62e070308a6ae070304a72e0702fca7ae0702f8a80e0702f8a88e0702f4a8ee0702f4a94e0702f4a9ae0702f4aa0e0702f4aa4e0702f4aaae0702f8aaee0702fcab2e070300ab6e070304abae070308abee070310ac0e070318ac2e07031cac4e070324ac6e07032cac6e070334ac8e070338ac8e070340ac8e070348ac8e070350ac8e070358ac8e070360ac6e070364ac4e07036cac4e070374ac0e01afb8c6bce71ae3b06b4f11ac3d86acfc1a9c0869f081a643d328c2a3465cae070369308a49f495d6e070355228c477b81c0d2279381c0cf27ab81c0ce27c381c0cc27db81c0cb27f381c0c9280381c0c8281b81c0c6283381c0c5284381c0c3285b81c0c1287381c0be288b81c0bc28a381c0b928bb81c0b628db81c0b328fb81c0af291b81c0ab294381c0a6297381c0a029ab81c09929db81c0922a1381c08e2a4381c08d2a6381c08d2a8381c08d2aa381c08e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13202 :=
  Segment.checked (readColumns 128 0x98b81c069298381c066297381c062296b81c05f295b81c05d295381c05a294381c057293381c09b4d954e46e0702653252390b81c0984c140e3ee07025d2e4e38e381c0964b12ce32e0702552a4938ab81c0944a120e24e07024d2646387381c0b95ca492444485381c0b95ca492443482b81c0cd66ae57291489055fee070335884037cb81c0d5618fcde2e07036d8c3e372381963d26a0f05c03c172b81c03b275381c03b277381c03b279381c03b27b381c03b27d381c03b27f381c03c280b81c03c282b81c03d284381c03e285b81c03f287b81c040289381c04128a381c04228b381c04428c381c04528d381c04728e381c04928eb81c04b28f381c04d28fb81c04f290381c052290b81c054290b81c057290381c05a28fb81c05d28eb81c06028db81c06328cb81c06628b381c06a289b81c06e288381c072286b81c076285381c07a283b81c07e282381c082280b81c08727f381c08c27e381c09127d381c09627bb81c09b27ab81c0a1279b81c0a6278b81c0ac277b81c0b3276b81c0b9275b81c0c1274381c0ca271b81c0d6200000000000000000000000000000000000006db205c4e0703109cae0703089d0e0703049d4e0703009dae0703049dee0703089e2e07030c9e6e0703149eae0703209f2e07032ca02e070338a0cf379b81c0d33853adc4e070364e18e6186b81c0dc287381c0d6287b81c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨216,224,160,176,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14608 :=
  Segment.checked (readColumns 128 0x226e07032ca26e07031ca26e070310a26e070300a26e0702f4a26e0702e8a26e0702d8a26e0702cca26e0702c0a26e0702b8a26e0702aca24e0702a0a24e070298a24e07028ca22e070284a22e070278a20e070270a1ee070268a1ce070260a1ae070258a18e070250a16e070248a14e070244a10e07023ca0ee070238a0ae070234a06e070230a02e070228a00e0702249fae0702249f6e0702209f2e07021c9eee0702189e8e0702189e4e0702189dee0702189d8e0702189d2e0702189cce0702189c6e07021c9c08716e2205b089169a245988b1622305788d15aa3c5dce070371509537db81c0d8282381c0d4285b81c0d2289381c0d028c381c0cd28f381c0cc291b81c0ca294381c0c8296b81c0c7298b81c0c629b381c0c529d381c0c429eb81c0c42a0b81c0c32a2b81c0c32a4381c0c32a5b81c0c32a7381c0c42a8b81c0c42a9b81c0c52ab381c0c62ac381c0c62ad381c0c72ae381c0c92af381c0ca2afb81c0cb2b0b81c0cd2b1381c0ce2b1381c0d02b1b81c0d12b2381c0d32b2381c0d42b2381c0d62b2381c0d82b2381c0d92b2381c0db2b1b81c0dc2b1b81c0de2b13806c2e34c238abee750a1cabceb52a08ab8f0549fcab4f5559f0ab0fa569e8aab00571e0aa507579d8a9d0e579d4a9515579cca891d571c8a712c73381c0db549c91dae0703554871379381c0d2501c4deae070341367137cb81c0ce4b9c8df8e070331267237fb81c0cb481cce04e0703251874382b81c0c7441d4e10e0703150878385b81c0c2287381c0c0288b81c0bd28a381c0bb28c381c0b728db81c0b428fb81c0b0291b81c0ac293b81c0a7296381c0a1298b81c09829bb81c08c29eb81c0862a2381c0832a4b81c0832a7381c0832a9381c0852ab381c0862ad381c0872) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13539 :=
  Segment.checked (readColumns 128 0x26ee07018ca6ae070180a66e070174a62e070168a5ee07015ca5ae070150a56e070148a52e070261304f393381c0974b934e48e0702592c4b390b81c0944a120e3ce07024d264638db81c09249110e2ee070249244338a381c09148904e20e0702e17090480fd216e0702e1708f478f920ce07033198b85c23d1e3d580381c0cd610ecdf4e070351843a379381c0da628e4dc8e0658e49a63816f8e05cae0700dc9d2e0700dc9dce0700dc9e4e0700dc9ece0700dc9f4e0700e09fae0700e0a02e0700e4a08e0700e4a10e0700e8a14e0700eca1ae0700f4a1ee0700f8a22e0700fca26e070104a2ae07010ca2ce070110a2ee070118a30e070120a32e07012ca32e070134a34e07013ca34e070148a32e070154a30e070160a2ce07016ca28e070178a24e070184a20e070194a1ae0701a0a16e0701b0a10e0701c0a0ce0701d0a08e0701e4a02e0701f49fee0702049fae0702189f6e07022c9f4e0702409f0e0702549ece07026c9eae0702809e6e0702989e4e0702b09e0e0702c89dee0702e49dae0703049d4e0703249c8e070358800000000000000000000000000000000001b6c31702fc5cae0702f49d0e0702ec9d6e0702ec9dce0702ec9e0e0702f09e6e0702f49eae0702f89eee0703009f2e07030c9fae070318a04e070324a0ee070334a16f57ab81c0d23873adc4e070364e20e6188b81c0dc289381c0d5289381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨216,224,176,192,79872,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13954 :=
  Segment.checked (readColumns 128 0x86b81c0cd286b81c0c9286b81c0c6286b81c0c2287381c0bf287381c0bc287381c0b9287381c0b6287381c0b3287381c0b0287381c0ad287381c0ab287381c0a8287381c0a6286b81c0a3286b81c0a1286381c09e286381c09c285b81c09a285381c098285381c096284b81c094284381c093283381c091282b81c090281b81c08e281381c08d280381c08c27f381c08b27e381c08a27d381c08927c381c08827b381c08727a381c087279381c086277b81c085276b81c085275381c085273b81c085272381c0852702185bc8616ca1c5a88716722058c8915f22856e8b177381c0dc5623cdf6e070360a08e070350a18e070348a26e07033ca32e070334a3ee070328a48e070320a52e07031ca5ce070314a66e070310a6ee070308a76e070304a7ee070300a86e070300a8ce0702fca92e0702fca9ae0702fcaa0e0702fcaa4e0702fcaaae070300ab0e070300ab4e070304ab8e070308abce07030cac0e070310ac4e070318ac6e07031cac8e070324acae07032cacce070330acee070338acee070340ad0e070344ad0e07034cad0e070354ad0e07035cacee070360acee070368acce070370acce070378ac8e01b1b906c4e91b03b46bcf21ae3e06b4fd4b234aaf034da1caa9094ea10aa3104f204a991972b81c0da4e20128b2476381c0d44ba051e0e0703452282379b81c0ce27bb81c0cc27d381c0cb27e381c0c927fb81c0c7281381c0c6282381c0c4283b81c0c2285381c0c1286b81c0bf287b81c0bc289381c0ba28ab81c0b828c381c0b528e381c0b228fb81c0ae292381c0ab294381c0a6297381c0a229a381c09c29e381c0972a1b81c0922a4b81c0902a7381c08f2a9381c08f2ab381c08f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13248 :=
  Segment.checked (readColumns 128 0x260e07019ca5ee07018ca5ce070180a58e070174a56e070168a52e0702713857393b81c09a4d150e4ce0702653252391b81c0984c13ce42e07025d2e4d38fb81c0964b12ce38e0702552a4938cb81c09349918e2ce07024d2645389381c0b95ca492443487381c0b95ca452241485381c0b85c2412040482b81c0cc662e1708f478f9600e070339823d37cb81c0d5608f0de2e07036d883b372381943a2698e45be39172381c038274b81c038276b81c038278b81c03827ab81c03827cb81c03827eb81c039280381c039282381c03a283b81c03b285381c03b286b81c03c288381c03e289b81c03f28ab81c04028b381c04228c381c04428cb81c04628db81c04828e381c04a28e381c04c28eb81c04f28eb81c05128eb81c05428e381c05728db81c05a28cb81c05d28bb81c06028a381c064289381c067287b81c06b286381c06f285381c073283b81c077282b81c07c281381c080280381c08527f381c08a27db81c08f27cb81c09427bb81c09927b381c09f27a381c0a5279381c0ab278381c0b1277b81c0b8276381c0c0274b81c0c9272381c0d6200000000000000000000000000000000000006ab305c0c5171b81c0c2273381c0c1274b81c0c1275b81c0c1276b81c0c2277b81c0c3278b81c0c5279381c0c727a381c0ca27eb81c0ce281bc5e2e874381c0d3483bb1c4e070364e12e6185b81c0dd285b81c0d6286381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨208,216,160,176,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 14578 :=
  Segment.checked (readColumns 128 0x88b81c0c9288b81c0c5288b81c0c2288b81c0bf288b81c0bb288b81c0b8288b81c0b5288381c0b2288381c0b0288381c0ad288381c0aa287b81c0a8287b81c0a6287381c0a3286b81c0a1286b81c09f286381c09d285b81c09b285381c099284b81c097284381c096283381c094282b81c093281b81c091280b81c090280381c08f27f381c08e27e381c08d27d381c08d27c381c08c27ab81c08b279b81c08b278381c08b277381c08b275b81c08b274381c08b272b81c08b271381c08c26fa305b68d16ba385a68f166a4458c9315ea5456a97155a705d6e0703749f2e070360a06e070350a16e070348a24e070340a30e070338a3ce070330a46e07032ca52e070324a5ae070320a64e070320a6ce07031ca74e070318a7ce070318a84e070318a8ce070318a92e070318a98e070318a9ee07031caa4e07031caaae070320aaee070324ab2e070324ab8e070328abce07032cac0e070334ac2e070338ac4e07033cac6e070344ac8e070348acae070350acce070354acce070358acce070360acce070364acce07036cacce070370acae0703792a8e3b23813c852b1b8946812b13994e7e2b0ba9547b2afbbd5a782af3d15e762ae3e562742acbf964732ab41564712a9c2d64702a7c49626e2a5465606d2a1c8d5e6c272381c0dd551b0ddae0703594a6c379381c0d2501b0dece07033d366c37d381c0cd4b9b4dfae07032d266d380b81c0c9479b8e08e07031d166f383b81c0c5439c4e14e07030d0474386b81c0c1288381c0bf28a381c0bc28bb81c0b928d381c0b628f381c0b3291381c0b0293381c0ac295381c0a8297b81c0a329a381c09d29d381c0962a0b81c08e2a3381c0892a6381c0872a8b81c0862aab81c0872acb81c0882aeb81c0892b0381c08a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13621 :=
  Segment.checked (readColumns 128 0x9ab81c05c299b81c059298b81c056298381c053297381c051296381c0974b938e52e0702592c4c393b81c0954a924e4ae0702512847391381c09349914e3ee070249244338e381c09148904e30e070241203f38ab81c08f478f4e22e0702dd6e8e470f1218e0702dd6e8d468e920ee07033198b75ba351a39581381c0cb610e0df6e07034d823637a381c0d9620d8dd0e0648d49a23416e8d05c6e0700cc9d0e0700cc9d8e0700cc9e2e0700cc9eae0700cc9f2e0700d09f8e0700d0a00e0700d4a06e0700d8a0ce0700d8a12e0700e0a16e0700e4a1ae0700e8a1ee0700f0a22e0700f4a24e0700fca28e070104a2ae07010ca2ae070114a2ce07011ca2ce070124a2ce070130a2ce070138a2ae070144a28e070150a24e07015ca20e070168a1ce070178a18e070184a14e070194a10e0701a4a0ce0701b4a08e0701c4a04e0701d8a00e0701e89fce0701fc9fae07020c9f6e0702209f4e0702349f0e07024c9eee0702609ece0702789eae0702909e8e0702a89e4e0702c09e2e0702dc9dee0702f89d8e07031c9cee07034880000000000000000000000000000000001a4c616eaf85c4e0702ec9cce0702e49d2e0702e09d8e0702e09dce0702e09e0e0702e49e4e0702e89e8e0702f09ece0702f89f0e0703049f4e07030c9fce07031ca0ae07032ca12f47a381c0d03863b5c6e07035ce1ce8187b81c0de288381c0d7288381c0d2288b81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨208,216,176,192,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13941 :=
  Segment.checked (readColumns 128 0x85b81c0cb286381c0c7286381c0c4286381c0c1286381c0bd286381c0ba286381c0b8286381c0b5286381c0b2285b81c0af285b81c0ad285b81c0aa285b81c0a8285381c0a6285381c0a3284b81c0a1284381c09f284381c09d283b81c09b283381c099282b81c097282381c096281b81c094280b81c09327fb81c09227f381c09127e381c09027d381c08f27c381c08e27b381c08d27a381c08c279381c08b278381c08b277381c08a275b81c08a274b81c08a273381c08a271b81c08a27022c5ba8b16ca305a88d167a385908f16024457092158a545d6e0703749f2e070360a06e070350a16e070348a24e07033ca32e070334a3ee07032ca48e070328a54e070320a5ce07031ca66e070318a70e070314a78e070310a80e07030ca88e07030ca8ee070308a96e070308a9ce070308aa2e070308aa8e07030caaee07030cab2e070310ab8e070310abce070314ac0e070318ac4e07031cac6e070324acae070328acce070330acee070334ad0e07033cad2e070340ad2e070348ad4e07034cad4e070354ad4e07035cad4e070360ad2e070368ad2e070370ad0e070378acee01b338c6cae81b1bb06c4f14d21cac0f64f20cabcfb50200ab701511f4ab107511ecaab0d511e8aa314511e0a991d71b81c0dd501dd2892a76381c0d44d9e11e2e0703412c7937ab81c0ce481e8df0e070331147c37db81c0ca27f381c0c8280b81c0c6282381c0c4283b81c0c3285381c0c1286b81c0bf287b81c0bd289381c0bb28ab81c0b828c381c0b628e381c0b328fb81c0b0291b81c0ad293b81c0aa296381c0a6298b81c0a229c381c09e29fb81c09a2a3381c0962a6381c0932a8b81c0922aab81c0912acb81c0912aeb81c0912) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13316 :=
  Segment.checked (readColumns 128 0x25ee070180a5ce070170a58e070164a56e070158a54e0702693453394381c0994c944e4ce07025d2e4e392381c0964b12ce44e0702552a4938fb81c0944a11ce3ae07024d264538d381c0924910ce2ee0702452241389b81c0b85c241203f487b81c0b85c23d1e3d485b81c0b75ba391c3c483b81c0cc662dd6e8d468e9602e070335803937db81c0d4600e0de6e070365863737438190362688d45b835171b81c034274381c034276381c034278381c03427a381c03427c381c03427e381c03527fb81c035281381c036283381c037284b81c037286381c038287b81c03a288b81c03b289b81c03d28a381c03e28b381c04028bb81c04228c381c04428cb81c04628cb81c04928cb81c04b28cb81c04e28cb81c05028c381c05328b381c05628a381c059289381c05d288381c060287381c064286381c068284b81c06c283b81c070282b81c074281b81c079280b81c07d27fb81c08227eb81c08727db81c08c27d381c09127c381c09727bb81c09c27ab81c0a227a381c0a8279381c0af278381c0b6277381c0bd276381c0c6273381c0d2200000000000000000000000000000000000006db105c0c0172381c0be273b81c0be275381c0be276381c0be276b81c0bf277b81c0c1278381c0c3278b81c0c5278b81c0c8279381c0cc2803c5d4e070344e0aef71b81c0d73843a4612e0185381c0d8285381c0d3285b81c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨208,216,160,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 12981 :=
  Segment.checked (readColumns 128 0x210e070330a0ee070320a0ee070314a0ee070308a0ee0702fca0ee0702f0a0ee0702e4a0ce0702dca0ce0702d0a0ce0702c4a0ce0702bca0ae0702b4a0ae0702a8a0ae0702a0a08e070298a08e070290a06e070288a04e070280a02e070278a02e070270a00e0702689fce0702649fae07025c9f8e0702589f4e0702549f0e0702509eee07024c9eae0702489e6e0702449e2e0702449dee0702409dae07023c9d6e07023c9d0e07023c9cce07023c9c6e07023c9c09016ea445b29216aa4c5a095165a585889915da70560a210075b81c0dd27cb81c0d7281b81c0d4285b81c0d2289381c0d028cb81c0ce28fb81c0cd292381c0cc294b81c0cb297381c0ca299b81c0ca29bb81c0ca29db81c0c929fb81c0c92a1b81c0c92a3b81c0ca2a5381c0ca2a7381c0ca2a8b81c0cb2aa381c0cc2abb81c0cc2acb81c0cd2ae381c0ce2af381c0cf2b0381c0d02b1381c0d12b2381c0d22b2b81c0d32b3b81c0d52b3b81c0d62b4381c0d72b4b81c0d82b4b81c0d92b5381c0da2b5381c0db2b4b81c0dc2b4b81c0dd2b4b806d0e01b3b8c6cce71b2bb06c6f04c210ac4f54ea00ac0fa4f9f4abb00509e8ab506519e0aaf0c519dcaa912519d4a9f1a519d0a9322511cca793271b81c0dd4f1cd1dae0703552e74378b81c0d1481d8deae07033d107a37cb81c0cd27e381c0cb27fb81c0c9280b81c0c7282381c0c5283b81c0c4285381c0c2286381c0c0287b81c0be289381c0bc28ab81c0b928c381c0b728db81c0b428f381c0b2290b81c0af292b81c0ac294b81c0a9297381c0a529ab81c0a229e381c09e2a2b81c09b2a6381c0982a9381c0962abb81c0952adb81c0942afb81c0942) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13038 :=
  Segment.checked (readColumns 128 0x256e070178a56e070168a52e07015ca50e0702693454393b81c0994c944e4ae07025d2e4e392381c0964b130e44e0702552a49390381c0944a11ce3ce070249244438db81c09148908e30e070241204038b381c0b85c23d1e3e489381c0b75ba391c3c487b81c0b75ba351a3a485b81c0cc662dd6e8d468e560ce07031d7837380b81c0ce5e0d8df6e0703517c35379b81c0da608d0dd0e0638cc9a03216d8c85c4e0700c49cce0700c49d6e0700c49dee0700c49e6e0700c49ece0700c49f4e0700c89fae0700c8a02e0700cca08e0700cca0ee0700d0a12e0700d8a16e0700dca1ae0700e0a1ce0700e8a1ee0700f0a20e0700f8a20e070100a22e070108a22e070110a22e070118a20e070124a20e07012ca1ee070138a1ce070144a18e070154a14e070160a10e07016ca0ce07017ca0ae07018ca06e07019ca02e0701aca00e0701c09fce0701d09fae0701e49f6e0701f89f4e07020c9f2e0702209f0e0702349eee0702489ece0702609eae0702789e8e0702909e6e0702a89e4e0702c09e2e0702dc9dee0702f89d8e0703189cee07034880000000000000000000000000000000000001a8ca16f30c5c4e0703049c8e0702fc9cce0702fc9d0e0703009d4e0703009d6e0703089d8e0703109d8e0703189d8e0703249d4e0703349cee070344a00f371381c0d7382ba860ce0183b81c0d9283b81c0d4284381c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨216,224,160,176,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 14569 :=
  Segment.checked (readColumns 128 0x220e070330a20e070320a20e070310a20e070304a1ee0702f4a1ee0702e8a1ee0702dca1ee0702d0a1ee0702c4a1ee0702bca1ee0702b0a1ce0702a4a1ce07029ca1ae070294a1ae070288a18e070280a18e070278a16e070270a14e070268a12e070260a10e070258a0ee070250a0ce07024ca08e070248a04e070240a02e07023c9fee0702389fae0702349f6e0702309f2e07022c9eee07022c9eae0702289e4e0702289e0e0702249dae0702249d6e0702249d0e0702249cae0702289c4e0702289be8b16da2c5ae8c1692345988f162a4057a9215aa5455699177b81c0db27db81c0d7282b81c0d4286381c0d1289b81c0cf28d381c0cd290381c0cb292b81c0ca295381c0c9297b81c0c8299b81c0c729c381c0c629e381c0c52a0381c0c52a1b81c0c52a3b81c0c52a5381c0c52a7381c0c52a8b81c0c52a9b81c0c62ab381c0c62acb81c0c72adb81c0c82aeb81c0c92afb81c0ca2b0b81c0cb2b1b81c0cd2b2381c0ce2b2b81c0cf2b3381c0d12b3b81c0d22b3b81c0d42b4381c0d52b4381c0d72b4381c0d82b4381c0da2b4381c0db2b3b81c0dd2b3b81c0de4c228ecce04fa10acae4519fcac6e8539f0ac4ec551e8ac0f1561dcabcf6571d4ab8fb579d0ab501581c8aaf07581c0aa70e579bca9f15571b8a951c569b4a852773b81c0db549b51dce070355466d379b81c0d14f9b4dece07033d346d37d381c0cd4b1b4dfae07032d246e380381c0c9471bce06e07031d1470383381c0c5431c8e12e07030d0275386381c0c1287b81c0be289381c0bc28ab81c0b928cb81c0b628e381c0b328fb81c0af291b81c0ac293b81c0a7296381c0a3298b81c09d29bb81c09629f381c08d2a2381c0882a5381c0862a8381c0862aa381c0872ac381c0882ae381c0892) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13597 :=
  Segment.checked (readColumns 128 0x26ce070184a68e070178a66e07016ca62e070160a5ee070154a5ae0702653252395b81c0984c13ce52e07025d2e4d393381c0954a928e48e0702512848390b81c09349918e3ce070249244438db81c09148908e30e070241204038a381c0b85c23d1e3e488381c0b75ba391c3c485b81c0b75ba391c3b483381c0cc6630984b75ba351a3a680b81c0ce5f8e0df4e0703558037379381c0da620d8dc8e0648d49a43516f0d05c8e0700d09d0e0700d09dae0700d09e2e0700d09eae0700d09f2e0700d09f8e0700d4a00e0700d4a06e0700d8a0ce0700dca12e0700e0a16e0700e4a1ce0700eca20e0700f0a22e0700f8a26e0700fca28e070104a2ae07010ca2ce070114a2ce07011ca2ee070128a2ee070130a2ce07013ca2ce070148a2ae070154a26e070160a22e07016ca1ee070178a1ae070188a14e070198a10e0701a8a0ce0701b8a08e0701c8a04e0701d8a00e0701ec9fce0701fc9fae0702109f6e0702249f4e0702389f0e07024c9eee0702649ece0702789e8e0702909e6e0702a89e4e0702c49e0e0702e09dce0703009d6e0703209cae070354800000000000000000000000000000000001a8c816fb045c6e0702f89cce0702f09d2e0702ec9d8e0702ec9dee0702f09e2e0702f49e6e0702f89eae0703009eee07030c9f2e0703149fce070324a08e070334a10f47a381c0d2385badc4e070364e1ae6187381c0dc287b81c0d5287b81c0d02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨216,224,176,192,86016,92160⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13900 :=
  Segment.checked (readColumns 128 0x214e070334a14e070328a14e070318a14e07030ca14e070300a14e0702f4a14e0702e8a14e0702dca14e0702d0a14e0702c4a14e0702b8a14e0702b0a14e0702a4a12e07029ca12e070294a12e070288a10e070280a0ee070278a0ee070270a0ce070268a0ae070260a08e070258a06e070254a04e07024ca00e0702489fee0702449fae0702409f6e07023c9f2e0702389f0e0702349ece0702309e8e07022c9e2e0702289dee0702289dae0702249d6e0702249d0e0702249cce0702249c6e0702249c08916e2285b08b169a2c59c8c163a3457e8f15ba4055e93177b81c0db27e381c0d7282b81c0d4286b81c0d128a381c0cf28d381c0cc290381c0cb293381c0c9295b81c0c7298381c0c629ab81c0c529cb81c0c329eb81c0c32a0b81c0c22a2b81c0c12a4b81c0c12a6381c0c12a7b81c0c12a9381c0c12aab81c0c12ac381c0c22adb81c0c22aeb81c0c32afb81c0c42b0b81c0c52b1b81c0c62b2b81c0c72b3381c0c92b4381c0ca2b4b81c0cc2b5381c0cd2b5381c0cf2b5b81c0d12b5b81c0d22b6381c0d42b6381c0d62b5b81c0d72b5b81c0d92b5b81c0db2b5381c0dd2b4b806d0e11b3b986ccea1b23bd248e2b1bd132862b0be53a822af3f93c7f2ae411407d2acc29407b2aac45407a2a8c69cce0703653a794a5c91dae07034d307949f4d1e2e070341267a47ab81c0cd469f0df0e07032d0c8037db81c0c927f381c0c7280b81c0c6281b81c0c4283381c0c2284b81c0c0285b81c0bf287381c0bd288b81c0ba28a381c0b828bb81c0b628d381c0b328eb81c0b0290381c0ad292381c0aa294381c0a6297381c0a229a381c09e29e381c0992a1b81c0952a5381c0932a7b81c0922a9b81c0912ac381c0912) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13296 :=
  Segment.checked (readColumns 128 0x97b81c065297381c061296b81c05e296381c05b295381c09c4e160e52e07026d3655393b81c0994c948e4ae070261304f391b81c0974b934e42e0702552a4a38fb81c0944a120e38e07024d264638cb81c09249110e2ce0702452242389381c0b85c2412040487b81c0b85c23d1e3e485381c0b85c23d1e3d483381c0c75f8ece00e07033d7c3a37d381c0d5600e4de4e070369863837238192372690d85ba35171b81c035274381c035276381c035278381c03527a381c03527c381c03527db81c03527fb81c036281381c037282b81c037284b81c038286381c039287b81c03a288b81c03c289b81c03d28ab81c03f28b381c04128bb81c04328c381c04528cb81c04728d381c04928d381c04c28d381c04e28d381c05128c381c05428bb81c05728ab81c05a289b81c05d288b81c061287381c065286381c068285381c06c283b81c070282b81c075281b81c079280b81c07e27fb81c08327eb81c08727db81c08d27d381c09227c381c09727b381c09d27ab81c0a3279b81c0a9279381c0b0278381c0b7277381c0bf275b81c0c8272381c0d52000000000000000000000000000000000000006e3185c4e07030c9cae0703049d0e0703049d4e0703049d8e0703089dce07030c9dee0703149e0e07031c9e2e0703289e8e070338a00ed75381c0d23823b5c4e070364e0ee7184381c0dd284381c0d6284b81c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨216,224,160,176,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 14522 :=
  Segment.checked (readColumns 128 0x86381c0cc286381c0c8286381c0c5286381c0c1286381c0be286381c0bb286381c0b8286381c0b5285b81c0b2285b81c0b0285b81c0ad285381c0ab285381c0a8284b81c0a6284b81c0a4284381c0a2283b81c0a0283381c09e283381c09c282b81c09a282381c098281381c097280b81c09527fb81c09427f381c09327e381c09227d381c09127c381c09027b381c08f27a381c08e279381c08e278381c08d276b81c08d275b81c08d274381c08d273381c08d271b81c08d2702385ba8f16ca3c5aa911682485969416225857898159274401dee07036c9f8e070358a0ce07034ca1ce070340a2ae070338a36e070334a42e07032ca4ee070328a58e070324a62e070320a6ae07031ca74e070318a7ce070318a84e070318a8ce070314a94e070318a9ae070318aa0e070318aa6e070318aace07031cab2e070320ab8e070320abce070324ac0e070328ac4e07032cac8e070330acce070338acee07033cad0e070340ad2e070348ad4e07034cad6e070350ad6e070358ad8e07035cad8e070364ad8e070368ad6e07036d2e853b5b81c0dd4f200ed4e0511f0ad4e1531e4ad2e5549dcacee9559d0acced569c8acaf2579c4ac6f7581bcac2fc581b8abd02589b0ab708581acab10e579a8aa915571a4aa11c561a0a932673b81c0da541a11dee0703514468379b81c0d04e9a0deee070339326937db81c0cb4a1a4dfce070325206a380b81c0c7461ace08e070315106d384381c0c3419bce16e070304fc72387381c0bf288b81c0bd28a381c0ba28bb81c0b728d381c0b528eb81c0b2290381c0ae292381c0ab294381c0a7296381c0a3298b81c09e29bb81c09929f381c0932a2b81c08e2a5b81c08a2a8b81c0892aab81c0892ad381c08a2aeb81c08a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13641 :=
  Segment.checked (readColumns 128 0x9ab81c05f299b81c05c299381c058298381c055297381c0994c948e5ae070261304f395b81c0974b934e52e0702552a4a393381c0944a120e48e07024d2645390b81c0924910ce3ce070245224138db81c090480fce30e07023d1e3d38a381c0b75ba391c3b488381c0b75ba351a3a486381c0cb65ad96c8c460e160ee0703197a37380b81c0cf5e8d4df4e0703557e34379381c0da610ccdc8e0640c89a23216e0c45c6e0700c49cee0700c49d8e0700c49e0e0700c49e8e0700c49eee0700c49f6e0700c89fee0700c8a04e0700cca0ae0700d0a0ee0700d4a14e0700d8a18e0700dca1ce0700e4a1ee0700eca22e0700f0a24e0700f8a26e070100a26e070108a28e070110a28e07011ca28e070124a26e070130a26e07013ca22e070148a20e070154a1ce070160a18e070170a14e07017ca10e07018ca0ce07019ca0ae0701aca06e0701bca02e0701d0a00e0701e09fce0701f49fae0702089f6e07021c9f4e0702309f2e0702449f0e07025c9eee0702749ece07028c9eae0702a49e6e0702c09e4e0702dc9e0e0702f89d8e0703209cae0703548000000000000000000000000000000000001b4c31702fc5cae0702f49d0e0702f09d6e0702f09dae0702f09dee0702f49e2e0702f89e6e0703009e8e0703089ece0703149f2e070324a00e070330a0af279381c0d23843b1c4e070364e16e7185b81c0dc286381c0d6286381c0d12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨216,224,176,192,92160,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13862 :=
  Segment.checked (readColumns 128 0x20ce070338a0ce070328a0ce07031ca0ce070310a0ce070300a0ce0702f4a0ce0702e8a0ce0702e0a0ce0702d4a0ce0702c8a0ce0702c0a0ce0702b4a0ce0702aca0ae0702a4a0ae070298a08e070290a08e070288a06e070280a04e070278a02e070270a00e07026ca00e0702649fce07025c9fae0702589f6e0702549f4e0702509f0e0702489ece0702489eae0702449e6e0702409e2e07023c9dee0702389dae0702389d4e0702349d0e0702349cce0702349c6e0702349c08d16f2345b48e16b23c5a490166a4458e9215fa5056c97156a6c41dee07036c9f8e070358a0ce07034ca1ce070340a2ae070338a38e070330a44e070328a50e070324a5ae07031ca64e070318a6ee070314a76e070310a7ee070310a86e07030ca8ee07030ca96e070308a9ee070308aa4e070308aaae07030cab0e07030cab6e07030cabae070310ac0e070314ac4e070318ac8e070318acce07031cad0e070324ad4e070328ad6e070330ad8e070334adae07033cadce070340adce070348adee07034cadee070354adee070358adee070360adee070368adce07036cadce070374adae01b638c6d6e74ba10ad4eb4da00ad0f04f1f4acef5501ecacafa509e4ac4ff511dcac105511d8abb0b511d0ab511509ccaad1a73381c0d94f1cd2a12476b81c0d24c9cd28f3179381c0cf4a1d11ece0703311c7537cb81c0ca441e0df8e0703209fee070318a04e070310a0ae070308a10e070300a14e0702f8a1ae0702f4a20e0702eca26e0702e0a2ae0702d8a30e0702d0a36e0702c4a3ce0702bca42e0702b0a4ae0702a4a52e070294a5ce070288a68e070278a76e070268a86e07025ca96e070254aa0e07024caaae070248ab31c8e381c0923) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13361 :=
  Segment.checked (readColumns 128 0x25ce0702894463396b81c0a05017ce58e0702793c5c395b81c09c4e160e54e07026d3655394b81c0994c948e4ee070261304f392b81c0974b934e46e0702552a4a390b81c0944a11ce3ee07024d264538e381c0924910ce32e0702e572914890522ce0702e17090480fd226e0702e1708f478f521ee0702dd6e8e470ed216e07033198c2612dd6e8d468e9a0ce0703257638380381c0cf5e0dcdf4e0703557c36379381c0da610d4dc8e0640d09a23316e0c85c4e0700c89cee0700c89d6e0700c49dee0700c49e6e0700c89eee0700c89f4e0700c89fce0700cca02e0700cca08e0700d0a0ee0700d4a14e0700d8a1ae0700dca1ee0700e4a22e0700e8a26e0700f0a28e0700f8a2ae070100a2ce070108a2ee070110a2ee070118a2ee070124a2ee07012ca2ee070138a2ae070144a26e070150a24e07015ca20e07016ca1ce070178a18e070188a14e070198a10e0701a8a0ce0701b8a08e0701c8a04e0701dca00e0701ec9fee0702009fae0702149f6e07022c9f4e0702409f2e0702589eee07026c9ece0702849e8e0702a09e6e0702bc9e2e0702d89dee0702f89d8e07031c9cae070354800000000000000000000000000000000000001b0c91703105c8e0703089cce0703049d2e0703049d6e0703089d8e07030c9dce0703149dee07031c9dee0703289dce0703389f8f174381c0d2380bb5c4e070364e08e7182b81c0dd283381c0d7283381c0d22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨208,224,160,192,73728,98304⟩ := (cutF 86016 (cutA 216 (cutF 79872 (cutB 176 b0_ok b1_ok) (cutB 176 b2_ok b3_ok)) (cutF 79872 (cutB 176 b4_ok b5_ok) (cutB 176 b6_ok b7_ok))) (cutA 216 (cutF 92160 (cutB 176 b8_ok b9_ok) b10_ok) (cutF 92160 (cutB 176 b11_ok b12_ok) (cutB 176 b13_ok b14_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
