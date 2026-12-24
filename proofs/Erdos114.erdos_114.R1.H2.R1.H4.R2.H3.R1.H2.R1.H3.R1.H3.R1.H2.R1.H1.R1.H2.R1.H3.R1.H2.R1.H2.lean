import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
def b0 : Box := ⟨96,104,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14190 :=
  Segment.checked (readColumns 128 0x23ae0702c0a38e0702b4a36e0702aca36e0702a4a34e07029ca32e070294a2ee07028ca2ce070284a2ae07027ca28e070278a24e070270a20e07026ca1ce070268a18e070264a14e070260a10e070260a0ae07025ca06e07025ca00e0702589fce0702589f6e0702589f0e0702589eae0702589e4e07025c9dee07025c9d8e07025c9d2e0702609cce0702649c6e0702689c09b16e2705ae9d16827c590a015fa8c56aa7176b81c0dd27c381c0d9280b81c0d7284381c0d5287381c0d3289b81c0d128c381c0d028eb81c0cf290b81c0ce293381c0cd294b81c0cd296b81c0cd298381c0cc299b81c0cd29b381c0cd29cb81c0cd29e381c0ce29f381c0ce2a0381c0cf2a1381c0d02a2381c0d12a3381c0d22a4381c0d32a4b81c0d52a5381c0d62a5b81c0d72a5b81c0d92a6381c0da2a6381c0db2a5b81c0dd2a5b81c0de2a5380692e41a3ba468aee1a1bcc680f952268a790056248a6f0958238a5f1559a2c96a8815ba145708315c20456e8015b9f856c7d15a9ec5667a1589e455c78174b81c0db541e0de4e070355447837cb81c0d24e1e4dfce0703412c7a381b81c0ce481f0e10e07032d1280386b81c0c9288b81c0c728b381c0c528d381c0c328fb81c0c0291b81c0be294381c0bb296b81c0b8299381c0b529bb81c0b229db81c0af2a0381c0ab2a2381c0a72a4b81c0a32a6b81c09f2a9381c09a2ab381c0962ad381c0932aeb81c0902b0b81c08f2b2381c08f2b3b81c08f2b5381c0902b6b81c0912b8381c0912b9381c0932bab81c0942bbb81c0952bd381c0972be381c0992bf381c09b2c0381c09d2c1381c09f2c2381c0a22c2b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13529 :=
  Segment.checked (readColumns 128 0x8c381c03928ab81c038288b81c037286b81c036284381c035281b81c08a450d0dfce070229143337bb81c0b55aa251232478381c0d66b32d96b55aa251232671b81a83126e0c45cce0700c49d8e0700c49e4e0700c89eee0700c89f6e0700cc9fee0700cca06e0700d0a0ce0700d4a12e0700d8a18e0700dca1ce0700e4a22e0700e8a26e0700f0a28e0700f4a2ce0700fca2ee070104a30e07010ca32e070114a32e07011ca32e070128a32e070130a32e07013ca30e070144a2ee070150a2ce07015ca28e070168a24e070178a20e070184a1ce070194a18e0701a4a12e0701b4a0ee0701c4a0ae0701d4a06e0701e8a04e0701f8a00e07020c9fce0702209fae0702309f8e0702449f4e0702589f2e07026c9f0e0702849eee0702989ece0702ac9eae0702c09e8e0702d89e4e0702f09e0e07030c9dae0703289cce0703588000000000000000000000188aa167a8c5ac9f16ea705c09a172381c099273b81c098274b81c097276381c097277381c098278381c098279381c09927a381c09a27ab81c09b27bb81c09d27c381c09e27cb81c0a027d381c0a227db81c0a527db81c0a827db81c0ab27d381c0ae27c381c0b227b381c0b6279381c0ba277381c0bf287c1dd4e070314e2d0072b81c0cc38cbe5c0d628e3c0638e718eb81c0de28eb81c0d928f381c0d528f381c0d128f381c0cd28fb81c0ca28fb81c0c628fb81c0c328fb81c0c028fb81c0bd28fb81c0ba28f381c0b728f381c0b528f381c0b22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨96,104,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14032 :=
  Segment.checked (readColumns 128 0x232e0702c8a30e0702c0a2ee0702b8a2ee0702aca2ce0702a4a2ae0702a0a26e070298a24e070290a22e070288a20e070284a1ce07027ca18e070278a14e070274a10e070270a0ce070270a08e07026ca02e07026c9fee0702689f8e0702689f4e0702689eee0702689e8e0702689e2e0702689dce07026c9d6e07026c9d2e0702709cce0702749c6e0702789c09f16e2805aea1168a8c594a61602a4401dae0703749f2e070364a04e07035ca12e070354a1ee07034ca2ae070348a34e070340a3ce07033ca46e07033ca4ee070338a56e070338a5ee070334a64e070334a6ae070338a70e070338a76e070338a7ce07033ca80e07033ca86e070340a8ae070344a8ee070348a90e07034ca94e070350a96e070354a9ae070358a9ce070360a9ce070364a9ce070368a9ce070370a9ce070374a9ae01a6b84698e51a53a8692ee1a33d148972a23e556902a04015e8c29dc21648929ac4d688625aa1056c8215ba0056c7e15b1f456a7b15a1e8564791581e055c771559d85d2e07036d4a76379b81c0d44f9dcdf4e070345327837fb81c0ce491e8e08e070331167d384b81c0ca287381c0c8289381c0c628bb81c0c428db81c0c2290381c0bf292b81c0bd294b81c0ba297381c0b8299b81c0b529c381c0b229eb81c0af2a0b81c0ac2a3381c0a92a5b81c0a52a7b81c0a22a9b81c09e2ac381c09a2ae381c0972b0381c0942b1b81c0932b3b81c0922b5381c0922b6b81c0922b8381c0932b9381c0932bab81c0942bc381c0952bd381c0962be381c0982bfb81c0992c0b81c09b2c1b81c09d2c2b81c09f2c3381c0a22c4381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13507 :=
  Segment.checked (readColumns 128 0x230e0700d8a2ae0700d4a22e0700d0a1ae0700cca10e0702251232382381c089448c4dfce070221103037c381c0b45a221102f478381c0d56ab2994b45a221102f671b81a62e26d8b85cce0700b89d8e0700b89e2e0700bc9ece0700bc9f6e0700c09fee0700c0a04e0700c4a0ae0700c8a10e0700cca16e0700d0a1ae0700d8a20e0700dca22e0700e4a26e0700e8a28e0700f0a2ae0700f8a2ce070100a2ee070108a2ee070110a2ee07011ca2ee070124a2ce070130a2ce07013ca2ae070144a28e070150a24e070160a20e07016ca1ce07017ca18e07018ca14e070198a10e0701aca0ee0701bca0ae0701cca06e0701dca04e0701f0a00e0702049fee0702149fce0702289fae07023c9f8e0702509f6e0702689f4e07027c9f2e0702909f0e0702a89eee0702bc9eae0702d49e8e0702ec9e2e0703049dce0703249cce070354800000000000000000000017eac165a8c5a69f16d26c5c099171b81c098272b81c097274381c097275381c097276b81c097277b81c097278b81c098279381c09927a381c09a27ab81c09c27b381c09d27bb81c09f27c381c0a227cb81c0a427cb81c0a727c381c0aa27bb81c0ad27b381c0b127a381c0b5278381c0ba276b81c0bf274b81c0c5288411cae070330e2afb70354a30f218cba4632e018d381c0db28d381c0d628d381c0d328db81c0cf28db81c0cb28db81c0c828db81c0c528db81c0c228db81c0bf28db81c0bc28d381c0b928d381c0b728d381c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨96,104,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 13778 :=
  Segment.checked (readColumns 128 0x234e0702c4a34e0702bca32e0702b4a32e0702a8a30e0702a0a2ee070298a2ce070290a2ae070288a28e070280a26e07027ca22e070274a20e070270a1ce070268a18e070264a16e070260a12e07025ca0ce070258a08e070258a02e0702549fee0702549f8e0702509f4e0702509eee0702509e8e0702509e2e0702509dce0702549d6e0702549d0e0702549cae0702589c4e07025c9be9716d2605a8991662685869c15da785dae0703749f2e070364a02e07035ca10e070350a1ee070348a28e070340a34e070338a3ce070334a46e07032ca4ee070328a56e070324a5ee070324a64e070320a6ae070320a70e070320a76e070320a7ce070324a82e070324a86e070328a8ae07032ca8ee070330a92e070334a96e070338a98e07033ca9ce070340a9ee070348a9ee07034caa0e070354aa0e07035caa0e070360aa0e070368a9ee070370a9ee070378a9ce01a638c696e81a4bb468ef21a23e0682fe19e41466d0f194c804014093151a3c5468c151a2854688150a185d0e07036d3488379381c0d427c381c0d127eb81c0cf280b81c0cd283381c0cb285381c0c9287381c0c7289381c0c528bb81c0c428db81c0c2290381c0c0292381c0bd294b81c0bb297381c0b9299b81c0b629bb81c0b329e381c0b12a0b81c0ae2a3381c0aa2a5381c0a72a7b81c0a42a9b81c0a02abb81c09d2adb81c09a2afb81c0982b1381c0972b2b81c0962b4381c0962b5b81c0962b7381c0962b8b81c0972b9b81c0982bb381c0992bc381c09a2bd381c09b2beb81c09d2bfb81c09f2c0b81c0a12c1381c0a32c2381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13178 :=
  Segment.checked (readColumns 128 0x8bb81c03a28a381c039288381c038286381c036284381c08b458d4e06e070229143437eb81c08a450d0deee0702d56a8a450cd1e0e070359accb65ad56a89448c99c6e0698c89b831173381c031276381c031279381c03127bb81c03227e381c032280381c033282381c034283b81c034285381c035286b81c037288381c038289381c03928ab81c03b28b381c03c28c381c03e28d381c04028db81c04228e381c04428eb81c04628eb81c04828f381c04b28f381c04d28eb81c05028eb81c05328e381c05628d381c05928c381c05c28b381c060289b81c063288b81c067287381c06b286381c06f284b81c073283b81c078282b81c07c281b81c081280b81c08527fb81c08a27eb81c08f27e381c09427d381c09927cb81c09e27bb81c0a427b381c0a927a381c0af279b81c0b4278b81c0bb277b81c0c2276381c0ca272b81c0d620000000000000000000000005d2dc598a916a2905b6a117027c5c6e0702789cae0702749d0e0702749d4e0702749d8e0702749dae0702789dee07027c9e0e0702809e4e0702849e6e07028c9e8e0702949e8e07029c9eae0702a89e8e0702b49e8e0702c09e6e0702cc9e2e0702dc9dce0702ec9d6e0703009d0e0703189cae070334a24fb70358a2cf118bba4630e018c381c0db28cb81c0d728cb81c0d328d381c0cf28d381c0cc28db81c0c828db81c0c528db81c0c228db81c0bf28db81c0bc28db81c0b928db81c0b628db81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨96,104,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13632 :=
  Segment.checked (readColumns 128 0x22ce0702d0a2ce0702c4a2ae0702bca28e0702b4a28e0702aca26e0702a4a24e07029ca22e070294a20e07028ca1ee070288a1ae070280a18e07027ca14e070274a10e070270a0ee07026ca0ae070268a04e070268a00e0702649fce0702649f6e0702609f0e0702609ece0702609e6e0702609e0e0702609dae0702609d6e0702649d0e0702649cae0702689c4e07026c9bc9b16d2705aa9e16727c58ca115ea8c564a8177381c0dd27cb81c0d9281381c0d6284b81c0d4288381c0d228b381c0d028db81c0cf290381c0cd292381c0cc294b81c0cb296b81c0cb298381c0ca29a381c0ca29bb81c0ca29d381c0ca29eb81c0ca2a0381c0ca2a1b81c0cb2a2b81c0cb2a3b81c0cc2a4b81c0cd2a5b81c0ce2a6b81c0cf2a7b81c0d02a8381c0d12a8b81c0d32a9381c0d42a9381c0d62a9b81c0d72a9b81c0d92a9381c0db2a9381c0dc2a8b81c0de2a838069ee51a73a4698ee1a53cc68ef91a23fc6810619d43c6611c104ea4c5428e15122c54489150a205408614f2145d2e0703692e87379381c0d327cb81c0d027f381c0cd281b81c0cb283b81c0c9285b81c0c7287b81c0c628a381c0c428c381c0c228e381c0c0290b81c0be292b81c0bc295381c0ba297b81c0b729a381c0b529cb81c0b329f381c0b02a1b81c0ae2a3b81c0ab2a6381c0a82a8b81c0a52aab81c0a22acb81c0a02aeb81c09d2b0b81c09b2b2b81c0992b4381c0992b5b81c0982b7381c0982b8b81c0982b9b81c0982bb381c0992bc381c09a2bdb81c09b2beb81c09c2bfb81c09e2c0b81c09f2c1b81c0a12c2b81c0a42c3b81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13175 :=
  Segment.checked (readColumns 128 0x22ee0700e0a28e0700d8a20e0700d4a18e0700d0a10e0702251232381b81c089448c4dfce070225123137bb81c0b45a2211030478381c0d56ab2994b45a221102f671b81a62f26d8b85cae0700b89d8e0700b89e4e0700b89eee0700bc9f6e0700bc9fee0700c0a06e0700c4a0ce0700c4a14e0700c8a18e0700d0a1ee0700d4a22e0700d8a26e0700e0a2ae0700e4a2ee0700eca30e0700f4a32e0700fca34e070104a36e07010ca36e070118a36e070120a36e07012ca34e070134a34e070140a32e07014ca2ee070158a2ae070168a26e070174a22e070184a1ee070194a1ae0701a4a14e0701b4a10e0701c4a0ce0701d4a0ae0701e8a06e0701fca02e07020ca00e0702209fce0702349fae0702489f6e07025c9f4e0702749f2e0702889eee0702a09ece0702b49e8e0702cc9e6e0702e89e0e0703049dae0703249cce0703548000000000000000000000000192a91692905b2a116f27c5c4e0702749c8e0702709cee0702709d2e0702709d6e0702709d8e0702749dce0702789dee07027c9e2e0702809e4e0702889e4e0702909e6e0702989e6e0702a49e6e0702b09e4e0702bc9e2e0702c89e0e0702d89dae0702ec9d6e0703009d0e0703149cae070330a1aff70358a24f3189bac628e018a381c0dc28ab81c0d828b381c0d428b381c0d128b381c0cd28bb81c0ca28bb81c0c728bb81c0c428bb81c0c128bb81c0be28bb81c0bb28bb81c0b928bb81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨104,112,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14193 :=
  Segment.checked (readColumns 128 0x8eb81c0b128e381c0af28db81c0ac28d381c0aa28d381c0a828cb81c0a628c381c0a428bb81c0a228ab81c0a028a381c09e289b81c09d288b81c09b288381c09a287381c099286381c098284b81c097283b81c096282b81c096281381c095280381c09527eb81c09527d381c09527c381c09527ab81c095279381c095277b81c095276381c096274b81c096273381c097271b81c0982702645b69a16b26c59e9d163a7857ca015a2945e0e0703709f4e070364a06e070358a12e070350a20e070348a2ae070344a34e07033ca3ee070338a46e070334a4ee070330a56e070330a5ee07032ca64e07032ca6ae07032ca70e070330a76e070330a7ce070330a80e070334a84e070338a88e07033ca8ce070340a90e070344a94e070348a96e07034ca98e070350a9ae070358a9ce07035ca9ce070364a9ce070368a9ce070370a9ae070374a9ae01a6384694e61a4ba868eef1a2bd4684fb51a64a7d0255244a710b57a34a611758a289668715aa1056a8215aa0456a7f15a1f45667c1589ec55e7a1561e45d6e0703694c79379b81c0d5501e4df4e070349347a37fb81c0cf4a1ece06e0703351a7e384381c0cb286381c0c9288b81c0c728ab81c0c528d381c0c328f381c0c0291b81c0be293b81c0bb296381c0b8298b81c0b529b381c0b229d381c0ae29fb81c0ab2a2381c0a72a4381c0a32a6b81c09f2a8b81c09a2aab81c0962acb81c0932aeb81c0902b0b81c08f2b2381c08f2b3b81c0902b5381c0902b6b81c0912b7b81c0922b9381c0932bab81c0942bbb81c0952bcb81c0972be381c0992bf381c09b2c0381c09d2c0b81c09f2c1b81c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13482 :=
  Segment.checked (readColumns 128 0x8db81c03b28c381c03a28a381c038288381c037286381c036284381c08b458d4e06e070229143437eb81c08a450ccdece0702d56a8a450cd1dce070365a63236a0c85c031173b81c031276b81c031279b81c03227bb81c03227e381c033280381c033281b81c034283b81c035285381c036286381c037287b81c039288b81c03a289b81c03c28ab81c03d28b381c03f28bb81c04128c381c04328cb81c04528d381c04728d381c04a28d381c04c28d381c04f28cb81c05128c381c05428bb81c05728ab81c05b289b81c05e288b81c062287381c065286381c069285381c06d284381c071283381c075282381c07a281381c07e280381c08327f381c08827eb81c08c27e381c09127d381c09627cb81c09c27c381c0a127bb81c0a627b381c0ab27a381c0b1279b81c0b7278b81c0bd277b81c0c4275b81c0cc271381c0da200000000000000000000000632b05a2a516c2845bc9e171381c09d272b81c09b273b81c09b275381c09a276381c09a277381c09b278381c09b279381c09c27a381c09d27ab81c09f27bb81c0a027c381c0a227cb81c0a427cb81c0a727d381c0a927d381c0ac27cb81c0b027bb81c0b327ab81c0b7278b81c0bc276b81c0c1287c15d2e07031ce2afe72381c0ce38c3ddc0d928dbb8636e318e381c0dd28e381c0d828eb81c0d428eb81c0d028eb81c0cc28f381c0c928f381c0c528f381c0c228f381c0bf28f381c0bc28f381c0b928eb81c0b628eb81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨104,112,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14029 :=
  Segment.checked (readColumns 128 0x232e0702cca30e0702c4a2ee0702bca2ce0702b0a2ce0702a8a2ae0702a0a28e070298a26e070294a22e07028ca20e070284a1ee070280a1ae070278a18e070274a14e070270a10e07026ca0ae070268a06e070268a02e0702649fce0702649f8e0702649f2e0702609ece0702609e8e0702649e2e0702649dce0702649d6e0702689d0e0702689cae07026c9c4e0702709be9d16da785aca0168284590a415fa9c564ae1078381c0dc27db81c0d8281b81c0d6285381c0d4288b81c0d228b381c0d128db81c0d0290381c0cf292b81c0ce294b81c0cd296b81c0cd298381c0cc29a381c0cc29bb81c0cc29d381c0cd29eb81c0cd2a0381c0ce2a1381c0ce2a2381c0cf2a3b81c0d02a4b81c0d12a5381c0d22a6381c0d32a7381c0d42a7b81c0d52a8381c0d62a8381c0d82a8b81c0d92a8b81c0db2a8381c0dc2a8381c0de2a7b8069ee21a6b98698eb1a53c0690f551a54a8afb54a3ca830256a2ca7b0a58220a6b15592149668315a2045687f15a1f85667c1591ec5627a1579e455a781549dc5d6e070365467737a381c0d44e9e0df4e0703412e79380381c0ce481ece0ae070331107f384b81c0ca287381c0c8289381c0c628b381c0c328db81c0c128fb81c0bf292381c0bd294b81c0ba296b81c0b7299381c0b529bb81c0b229e381c0af2a0b81c0ac2a2b81c0a82a5381c0a52a7b81c0a12a9b81c09e2abb81c09a2adb81c0972afb81c0942b1b81c0932b3381c0922b4b81c0922b6381c0922b7b81c0932b9381c0932bab81c0942bbb81c0952bd381c0962be381c0982bf381c09a2c0381c09b2c1381c09d2c2381c0a02c3381c0a22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 13457 :=
  Segment.checked (readColumns 128 0x236e0700e0a30e0700dca28e0700d4a20e0700d0a18e0700cca10e0702251232381b81c089448c4dfae0702d16888440c11ece0702d16888440c11dce070365a42f36a0bc5be2e173381c02e276b81c02f279381c02f27bb81c02f27db81c03027fb81c030281b81c031283381c032284b81c033285b81c034287381c036288381c037289381c039289b81c03a28ab81c03c28b381c03e28bb81c04028bb81c04228c381c04528c381c04728bb81c04928bb81c04c28b381c04f28b381c05228a381c055289b81c058288b81c05b287b81c05f286b81c063285b81c067284b81c06b283b81c06f282b81c073281b81c078281381c07c280381c08127fb81c08627f381c08b27eb81c09027db81c09527d381c09a27cb81c09f27c381c0a427bb81c0aa27b381c0b027ab81c0b5279b81c0bc278381c0c3276381c0cb271b81c0da200000000000000000000000612b859aa516aa845b89e1702705c6e07026c9cce0702689d2e0702689d6e0702689dae0702689dee07026c9e2e07026c9e4e0702749e8e0702789eae0702809ece0702849eee0702909f0e0702989f0e0702a49eee0702b09eee0702bc9eae0702cc9e6e0702dc9e0e0702ec9d8e0703009d0e070318a210172381c0ce38a3e5c0d828bbbc630e518c381c0de28c381c0d928cb81c0d528cb81c0d128d381c0ce28d381c0ca28d381c0c728d381c0c428d381c0c128d381c0be28d381c0bb28d381c0b828cb81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨104,112,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13783 :=
  Segment.checked (readColumns 128 0x8d381c0b328cb81c0b028cb81c0ae28c381c0ac28bb81c0a928bb81c0a728b381c0a528ab81c0a328a381c0a1289b81c09f289381c09e288381c09c287b81c09b286b81c099285b81c098285381c097284381c096283381c095281b81c094280b81c09427f381c09327e381c09327cb81c09327b381c093279b81c093278b81c093277381c093275b81c093274381c094272b81c0942702545bc9616ca5c5a4981652645849a15d2705e0e0703709f6e070364a06e070358a14e07034ca20e070344a2ce07033ca36e070334a40e070330a48e070328a52e070324a5ae070320a60e070320a68e07031ca6ee07031ca74e07031ca7ae07031ca80e07031ca84e070320a8ae070324a8ee070324a92e070328a96e07032ca9ae070330a9ce070338aa0e07033caa2e070340aa4e070348aa4e070350aa4e070354aa4e07035caa4e070364aa4e07036caa2e070370aa0e070378a9ee11a7394698ea1a53bc690f41a2be86850019ec2066f1110004ca5c53c9014fa3453e8b14ea285d6e070365248e379b81c0d327c381c0d027eb81c0ce280b81c0cc282b81c0ca285381c0c9287381c0c7289381c0c528b381c0c328d381c0c128f381c0bf291b81c0bd294381c0bb296b81c0b8298b81c0b629b381c0b329db81c0b12a0381c0ae2a2b81c0ab2a4b81c0a72a7381c0a42a9381c0a12abb81c09d2adb81c09a2af381c0982b1381c0972b2b81c0962b4381c0962b5b81c0962b7381c0972b8381c0972b9b81c0982bab81c0992bc381c09a2bd381c09c2be381c09d2bf381c09f2c0381c0a12c1381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13127 :=
  Segment.checked (readColumns 128 0x234e0700f0a2ce0700eca26e0700e4a1ee0700e0a16e0700dca0ee07022d1636381381c08b458d4df8e0702d56a8a450d11ece0702d56a8a450cd1dce070365a43336a0c85be32173b81c032276b81c032279381c03227bb81c03227e381c032280381c033282381c034283b81c035285b81c036287381c037288381c038289b81c03928ab81c03b28bb81c03c28cb81c03e28d381c04028db81c04228e381c04428eb81c04628f381c04928f381c04b28f381c04e28f381c05028eb81c05328eb81c05628db81c05928c381c05d28b381c06028a381c064288b81c067287b81c06b286381c06f285381c074283b81c078282b81c07c281b81c081280b81c08627fb81c08a27eb81c08f27e381c09427d381c09927c381c09f27bb81c0a427ab81c0aa27a381c0af279381c0b5278381c0bc277381c0c3275b81c0cb271381c0da200000000000000000000000005f2dc59aab16b29c5b8a41702885c6e0702849cce0702809d0e0702809d4e0702809d8e0702849dce0702849dee0702889e0e0702909e4e0702949e4e07029c9e6e0702a49e6e0702b09e6e0702b89e6e0702c49e4e0702d49e0e0702e49dce0702f49d6e0703089cee070320a150472381c0ce3893e5c0d928abbc62ae518b381c0de28bb81c0da28c381c0d528c381c0d228cb81c0ce28cb81c0cb28d381c0c728d381c0c428d381c0c128d381c0be28d381c0bb28d381c0b828d381c0b52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨104,112,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13622 :=
  Segment.checked (readColumns 128 0x8b381c0b528ab81c0b328ab81c0b028a381c0ae289b81c0ac289b81c0aa289381c0a8288b81c0a6288381c0a4287b81c0a2287381c0a1286381c09f285b81c09e284b81c09c283b81c09b283381c09a282381c099281381c09827fb81c09827eb81c09727d381c09727c381c09727ab81c097279381c097278381c097276b81c097275381c097273b81c098272381c0982702645bc9a16ca6c5a89c166a745889f15e284560a7178b81c0dc27e381c0d8282381c0d6285b81c0d3288b81c0d128bb81c0d028e381c0ce290b81c0cd293381c0cb295381c0ca297381c0ca299381c0c929ab81c0c929cb81c0c829e381c0c829fb81c0c92a1381c0c92a2381c0c92a3b81c0ca2a4b81c0cb2a5b81c0cc2a6b81c0cd2a7b81c0ce2a8b81c0cf2a9381c0d02a9b81c0d12aa381c0d32aa381c0d42aab81c0d62aab81c0d82aab81c0d92aa381c0db2aa381c0dd2a9b806a4e21a8b9869eeb1a6bc0696f51a43ec68b011a0c206771119847c401388f14f23053c8a14ea2053488175b81c0d8279b81c0d227cb81c0cf27f381c0cd281381c0cb283b81c0c9285b81c0c7287b81c0c5289b81c0c328bb81c0c228db81c0c0290381c0be292381c0bc294b81c0ba297381c0b7299b81c0b529c381c0b329eb81c0b02a1381c0ae2a3b81c0ab2a5b81c0a82a8381c0a52aa381c0a32acb81c0a02aeb81c09d2b0b81c09b2b2381c09a2b3b81c0992b5381c0982b6b81c0982b8381c0982b9b81c0992bab81c0992bc381c09a2bd381c09b2beb81c09c2bfb81c09e2c0b81c0a02c1b81c0a22c2b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13116 :=
  Segment.checked (readColumns 128 0x232e0700e8a2ce0700e0a26e0700dca1ee0700d4a16e0702291434383b81c08a450cce04e070225123237eb81c0b55aa25123147b381c0b45a2211030477381c0da688c0da82f16f8bc5cce0700bc9d8e0700bc9e4e0700bc9eee0700bc9f6e0700c0a00e0700c0a06e0700c4a0ee0700c8a14e0700cca1ae0700d0a1ee0700d4a24e0700d8a28e0700e0a2ae0700e8a2ee0700eca30e0700f4a34e0700fca34e070104a36e070110a36e070118a38e070120a36e07012ca36e070138a34e070140a34e07014ca30e07015ca2ce070168a26e070178a22e070184a1ee070194a1ae0701a4a16e0701b4a12e0701c4a0ee0701d8a0ae0701e8a06e0701fca02e0702109fee0702209fce0702349f8e07024c9f6e0702609f4e0702749f0e07028c9eee0702a09eae0702b89e8e0702d09e4e0702ec9dee0703089d8e07032c9c4e07036880000000000000000000000000196ab169a985b4a31702845c6e0702809cae07027c9cee07027c9d2e07027c9d6e0702809dae0702809dce0702849dee07028c9e0e0702909e2e0702989e4e0702a09e4e0702ac9e4e0702b89e2e0702c49e0e0702d09dee0702e09dae0702f09d4e0703049cee07031c9c8e070338a1afc70364a22f11893a0624e0189b81c0db28a381c0d728a381c0d328ab81c0d028ab81c0cc28b381c0c928b381c0c628b381c0c328b381c0c028b381c0bd28b381c0ba28b381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨96,104,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13893 :=
  Segment.checked (readColumns 128 0x8ab81c0b428a381c0b2289b81c0b0289381c0ae288b81c0ac288381c0aa287b81c0a9287381c0a7286b81c0a5286381c0a4285381c0a3284381c0a2283381c0a1282381c0a0281381c09f27fb81c09f27eb81c09e27d381c09e27c381c09e27ab81c09e279381c09e278381c09f276b81c09f275381c09f273b81c0a0272381c0a12702885bca316d2945aca61682a4592ac15e2cc4001dce0703709f4e070364a04e070358a14e070350a20e07034ca2ce070348a36e070340a40e070340a48e07033ca52e07033ca5ae070338a60e070338a68e070338a6ee070338a74e07033ca7ae07033ca80e070340a84e070340a8ae070344a8ee070348a92e07034ca96e070350a98e070354a9ce070358a9ee07035caa0e070360aa2e070364aa2e07036caa2e070370aa2e070374aa0e01a7b8869ce61a6ba8698ef52a4ca94f455238a8efa57228a890058a1ca7f0859a14a73115a208a5b215aa0096c7e15b1f456a7b15a1e8566791591e0560771571d8558751549d45d2e070369467537a381c0d44e1d8df6e0703412a77380381c0cd479e8e0ae07032d0a7f385381c0c9287b81c0c728a381c0c428c381c0c228eb81c0c0290b81c0be293381c0bc295b81c0b9298381c0b729ab81c0b429d381c0b129f381c0af2a1b81c0ac2a4381c0a92a6381c0a62a8b81c0a32aab81c0a02ad381c09d2af381c09a2b1381c0982b2b81c0962b4b81c0952b6381c0952b7b81c0942b9381c0952bab81c0952bbb81c0962bd381c0962beb81c0972bfb81c0992c0b81c09a2c1b81c09c2c2b81c09e2c3b81c0a02c4b81c0a22c5b81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13493 :=
  Segment.checked (readColumns 128 0x230e0700d0a2ae0700c8a22e0700c4a1ae0700c0a10e070221102f382381c087438b8dfce07021d0e2d37c381c0b359a190c2c478381c0d56ab2994b359a190c2c671b81a62b26d8ac5cae0700ac9d8e0700ac9e2e0700b09ece0700b09f4e0700b49fce0700b4a04e0700b8a0ae0700bca10e0700c0a14e0700c4a18e0700cca1ce0700d0a20e0700d8a24e0700dca26e0700e4a28e0700eca28e0700f4a2ae0700fca2ae070108a2ae070110a2ae07011ca28e070124a26e070130a26e07013ca24e070148a20e070154a1ce070164a1ae070170a16e070180a12e070190a10e0701a0a0ce0701b0a0ae0701c4a06e0701d4a04e0701e8a02e0701fca00e07020c9fee0702209fce0702389fae07024c9f8e0702609f6e0702749f6e07028c9f4e0702a09f2e0702b89eee0702cc9eae0702e89e6e0703009dee0703249cee0703548000000000000000000000170b11642905a29e16ba6c5ba9917025c5c8e0702589cee0702589d2e0702589d6e0702589dae0702589dee07025c9e2e0702609e6e0702649e8e07026c9eae0702709ece0702789eee0702849eee07028c9eee0702989eee0702a49ece0702b09e8e0702c09e4e0702d09dee0702e49d8e0702f89d0e0703109cae07032ca20fe70354a28f318abac62ae018b381c0dc28b381c0d828b381c0d428bb81c0d128bb81c0cd28bb81c0ca28bb81c0c728bb81c0c428bb81c0c128bb81c0be28b381c0bc28b381c0b928b381c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨96,104,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13755 :=
  Segment.checked (readColumns 128 0x88b81c0b7288381c0b5287b81c0b3287381c0b1286b81c0af286381c0ae285b81c0ac285381c0aa284381c0a9283b81c0a7283381c0a6282381c0a5281381c0a427fb81c0a427eb81c0a327db81c0a327c381c0a327b381c0a2279b81c0a3278381c0a3277381c0a3275b81c0a4274381c0a4272b81c0a5271381c0a626fa9c5b8a816c2a85a6ac166abc58ab510000077381c0dc27d381c0d8281b81c0d6285381c0d4288b81c0d328bb81c0d128e381c0d1290b81c0d0293381c0cf295381c0cf297381c0cf299381c0cf29b381c0cf29cb81c0cf29e381c0cf29fb81c0d02a1381c0d02a2381c0d12a3b81c0d22a4b81c0d32a5b81c0d32a6b81c0d42a7b81c0d52a8381c0d62a8b81c0d72a9381c0d92a9b81c0da2a9b81c0db2a9b81c0dc2a9b81c0de2a9b806a4e21a8b9d3a982a83ad4c8f2a73c1548b2a6bd55a882a53e960852a3c0564832a1c21668029f445687f29ac756a7d25a9ec56a7a15a1e4566781591dc560761571d4558741549cc54c73175381c0da501d0de8e07034d327537db81c0cf491dce02e070331167a383381c0c9285b81c0c7288381c0c528ab81c0c328cb81c0c128f381c0bf291381c0bd293b81c0ba296381c0b8298b81c0b629b381c0b329db81c0b12a0381c0ae2a2b81c0ac2a5381c0a92a7381c0a72a9b81c0a42abb81c0a22ae381c09f2b0381c09c2b2381c09a2b4381c0982b5b81c0972b7381c0972b8b81c0972ba381c0962bbb81c0972bd381c0972beb81c0982bfb81c0992c1381c09a2c2381c09b2c3381c09d2c4381c09e2c5381c0a02c6381c0a32c6b81c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 13483 :=
  Segment.checked (readColumns 128 0x8c381c03128ab81c030288b81c02e286b81c02d284381c086430b0e08e0702190c2b37f381c0b359a150a2a47c381c0b359a150a2a478381c0d6698a4dc6e0690a49b628172b81c028275b81c028278b81c02927ab81c02927d381c02a27eb81c02a280b81c02b282381c02c283b81c02d284b81c02e285b81c030286b81c031287b81c033288381c035288b81c036289381c038289b81c03a289b81c03d289b81c03f289b81c041289b81c044289381c047288b81c049288b81c04c288381c04f287381c053286b81c056286381c05a285381c05e284b81c062283b81c066283381c06a282b81c06e282381c073281b81c078281381c07d280b81c081280381c08727fb81c08c27fb81c09127f381c09627eb81c09c27e381c0a127e381c0a727d381c0ac27cb81c0b227bb81c0b827a381c0bf278381c0c8273b81c0d52000000000000000000000006229059c9e16aa6c5b69817025c5c6e0702589cce0702549d0e0702549d4e0702549d8e0702549dce0702589e0e07025c9e4e0702609e6e0702689e8e0702709eae0702789eae0702809ece0702889ece0702949eae0702a09e8e0702b09e6e0702c09e2e0702d09dce0702e09d6e0702f89d0e0703109cae07032ca130370354a20f6188bb4622e2189381c0dd289381c0d9289b81c0d6289b81c0d2289b81c0cf289b81c0cc289b81c0c9289b81c0c6289b81c0c3289b81c0c1289381c0be289381c0bc288b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨96,104,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13445 :=
  Segment.checked (readColumns 128 0x224e0702d8a24e0702d0a22e0702c8a20e0702c0a1ee0702b8a1ce0702b0a1ce0702a8a1ae0702a0a16e07029ca14e070294a12e07028ca0ee070288a0ce070284a08e070280a04e07027ca00e0702789fce0702749f8e0702749f2e0702749eee0702709e8e0702709e4e0702709dee0702709d8e0702749d2e0702749cee0702789c8e0702789c09f16ea805b2a116aa8c59ea4163a9c578ab10077381c0dc27d381c0d9281b81c0d6285381c0d4288b81c0d228bb81c0d028e381c0cf290b81c0ce293381c0cd295381c0cc297381c0cb299381c0cb29b381c0cb29cb81c0cb29e381c0cb29fb81c0cb2a1381c0cb2a2b81c0cc2a3b81c0cc2a4b81c0cd2a6381c0ce2a7381c0cf2a7b81c0d02a8b81c0d12a9381c0d22a9b81c0d32aa381c0d52aab81c0d62aab81c0d82aab81c0d92aab81c0db2aa381c0dd2aa3806a6e11a93986a0ea1a7bbc69af41a53e868f001a1c1c67d0f19ac6c5389114fa345428a150a205408714fa1453c8414da0c5d2e0703692687379b81c0d327d381c0cf27fb81c0cc282381c0ca284381c0c8286381c0c6288b81c0c428ab81c0c228cb81c0c028f381c0be291381c0bd293b81c0bb296381c0b8298b81c0b629b381c0b429d381c0b229fb81c0b02a2381c0ae2a4b81c0ab2a7381c0a92a9b81c0a62abb81c0a42adb81c0a12b0381c09f2b1b81c09d2b3b81c09c2b5381c09b2b6b81c09a2b8381c09a2b9b81c09a2bb381c09a2bc381c09a2bdb81c09b2beb81c09c2c0381c09d2c1381c09e2c2381c0a02c3381c0a22c4381c0a42c5381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13159 :=
  Segment.checked (readColumns 128 0x8bb81c03528a381c033288381c032286381c031284381c088440c0e06e070221102f37f381c0b45a21d0e2e47bb81c0b45a21d0e2d478381c0d56ab2994b359a190c2c671b81a62c26d8b05cae0700ac9d6e0700ac9e2e0700b09ece0700b09f6e0700b09fee0700b4a04e0700b8a0ce0700bca12e0700c0a18e0700c4a1ce0700c8a20e0700cca24e0700d4a28e0700dca2ae0700e0a2ce0700e8a2ee0700f0a30e0700f8a32e070104a32e07010ca32e070114a30e070120a30e07012ca2ee070138a2ce070144a2ae070150a26e07015ca22e07016ca1ee07017ca1ae070188a16e070198a14e0701aca10e0701bca0ce0701cca0ae0701e0a06e0701f4a04e070204a00e0702189fee07022c9fce0702449fae0702589f6e07026c9f4e0702849f2e0702989f0e0702b09ece0702c89e8e0702e09e4e0703009dce0703209cce070354800000000000000000000000018ca9167a8c5aca016e2785c09c171b81c09b273381c09b274381c09b275381c09b276381c09c276b81c09d277b81c09e278381c09f278b81c0a1278b81c0a3279381c0a5279381c0a8279381c0ab278b81c0ae278381c0b2277b81c0b6276b81c0ba275381c0bf273b81c0c5272381c0cc27035461af6187bb861ee3188381c0de288b81c0da288b81c0d6289381c0d3289381c0cf289b81c0cc289b81c0c9289b81c0c6289b81c0c3289b81c0c1289b81c0be289b81c0bb289b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨96,104,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13274 :=
  Segment.checked (readColumns 128 0x21ce0702e4a1ae0702dca18e0702d4a18e0702cca16e0702c4a14e0702bca12e0702b4a10e0702b0a0ee0702a8a0ce0702a0a08e07029ca06e070298a02e070294a00e0702909fce07028c9f8e0702889f4e0702849eee0702849eae0702849e4e0702849e0e0702849dae0702849d4e0702849d0e0702889cae0702889c4e07028c9bea416e2945b0a6169aa059aab162ab840001dce0703709f6e070360a08e070358a16e070350a24e070348a30e070340a3ae07033ca44e070338a4ee070334a56e070334a60e070330a68e070330a6ee070330a76e070330a7ce070330a82e070330a88e070330a8ee070334a92e070334a96e070338a9ce07033caa0e070340aa2e070344aa6e070348aaae07034caace070350aace070354aaee07035caaee070360aaee070368aaee070370aaee070374aace01ab3886a8e71a9bac6a2f01a7bd469afb1a540068d071a0c3c6751a4ea3893e8b1502245408615021453e8414ea0c5368214ca085d2e0703651e8637a381c0d227d381c0ce280381c0cb282b81c0c8284b81c0c6287381c0c4289381c0c228b381c0c028db81c0bf28fb81c0bd291b81c0bb294381c0b9296b81c0b7299381c0b529bb81c0b329e381c0b12a0b81c0af2a3381c0ad2a5b81c0ab2a8381c0a92aab81c0a72acb81c0a42af381c0a22b1381c0a02b3381c09e2b4b81c09d2b6381c09c2b8381c09c2b9b81c09b2bb381c09b2bc381c09b2bdb81c09c2bf381c09c2c0381c09d2c1381c09e2c2b81c09f2c3b81c0a12c4b81c0a32c5b81c0a52c6381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13172 :=
  Segment.checked (readColumns 128 0x22ee0700c8a26e0700c0a20e0700bca18e07021d0e2e384381c087438b4e06e0702190c2c37f381c0b359a190c2b47bb81c0b359a150a2a478381c0d7690a4dc6e0690a49b629172b81c029275b81c029278b81c02927b381c02927d381c02927f381c02a281381c02b282b81c02c284381c02d285b81c02e286b81c02f287b81c030288b81c032289b81c03428a381c03528ab81c03728b381c03928b381c03c28bb81c03e28bb81c04028bb81c04328b381c04528b381c04828ab81c04b28a381c04e289b81c051288b81c055287b81c058287381c05c286381c060285b81c064284b81c068284381c06d283381c071282b81c076282381c07b281381c07f280b81c084280381c08a27fb81c08f27f381c09427eb81c09a27e381c09f27db81c0a527cb81c0ab27c381c0b127b381c0b7279b81c0bf277b81c0c7273b81c0d52000000000000000000000000061aa459aa316a27c5b49d1702705c6e07026c9cae0702689cee0702689d2e0702689d6e07026c9d8e0702709dce0702749dee0702789e0e0702809e0e0702889e2e0702909e2e07029c9e2e0702a89e0e0702b49dee0702c49dce0702d49d8e0702e49d4e0702fc9cee0703109c8e07032c9c0d51843e4614f1185b94618e0186b81c0db286b81c0d8287381c0d5287381c0d1287b81c0ce287b81c0cb287b81c0c9287b81c0c6287b81c0c3287b81c0c1287b81c0be287381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨104,112,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13876 :=
  Segment.checked (readColumns 128 0x8ab81c0b628a381c0b3289b81c0b1289381c0af288b81c0ad288381c0ab287b81c0a9287381c0a8286b81c0a6286381c0a4285b81c0a3284b81c0a1283b81c0a0283381c09f281b81c09f280b81c09e27fb81c09d27e381c09d27d381c09d27bb81c09d27ab81c09d279381c09d277b81c09d276381c09d275381c09e273b81c09e272381c09f2702805bca116d28c5aaa416829c590aa15eabc4001e2e07036c9f8e070360a08e070358a16e070350a24e070348a2ee070344a3ae070340a42e07033ca4ce070338a54e070338a5ce070334a64e070334a6ae070334a72e070334a78e070338a7ee070338a84e07033ca88e07033ca8ee070340a92e070344a96e070348a9ae07034ca9ce070350aa0e070354aa2e070358aa4e07035caa6e070360aa6e070368aa6e07036caa6e070370aa6e070378aa4e01a8b8c6a0e71a7bb069af152244a96f654a30a90fc56a24a8b0257a18a810a58a0ca751359204a5b24599fc9667e1599f05647b1589e8560781579dc55a761551d854e75176381c0d8509d8deae07034d347737db81c0cf499e0e02e070335187b383381c0ca285381c0c8287b81c0c6289b81c0c428c381c0c228e381c0c0290381c0be292b81c0bb295381c0b9297b81c0b629a381c0b429cb81c0b129eb81c0ae2a1381c0ac2a3b81c0a92a6381c0a62a8381c0a32aab81c0a02acb81c09d2aeb81c09a2b0b81c0982b2b81c0962b4381c0952b5b81c0952b7b81c0952b8b81c0952ba381c0952bbb81c0962bd381c0972be381c0982bf381c0992c0b81c09a2c1b81c09c2c2b81c09e2c3b81c0a02c4b81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13437 :=
  Segment.checked (readColumns 128 0x236e0700d8a30e0700d0a28e0700cca20e0700c4a18e0702211030384381c088440bce06e07021d0e2e37eb81c0b45a21d0e2d47b381c0ca652d16887438b55dce070369a22c3698b05bc2c173381c02b276381c02c278b81c02c27b381c02c27d381c02d27f381c02d281381c02e282b81c02f284381c030285381c032286b81c033287b81c034288381c036289381c038289b81c03928a381c03b28ab81c03d28ab81c04028ab81c04228ab81c04428ab81c04728ab81c04928a381c04c289b81c04f289381c052288381c055287b81c059286b81c05d285b81c060285381c064284381c068283381c06c282b81c071281b81c075281381c07a280b81c07f280381c08427fb81c08927f381c08e27eb81c09327e381c09827db81c09d27d381c0a327cb81c0a827c381c0ae27b381c0b427ab81c0bb279381c0c2276b81c0ca271b81c0da2000000000000000000000005e2c4594a51692845b29e16fa705c4e0702689cae0702649cee0702649d4e0702649d8e0702649dce0702689e0e07026c9e2e0702709e6e0702749e8e07027c9eae0702849ece07028c9ece0702949ece0702a09ece0702ac9eae0702b89e6e0702c89e2e0702d89dce0702ec9d6e0703009d0e0703189c8e070334a20fb70360a26f118a3a0628e018ab81c0db28ab81c0d728ab81c0d328b381c0cf28b381c0cc28b381c0c928b381c0c628b381c0c328b381c0c028b381c0bd28b381c0bb28ab81c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨104,112,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13776 :=
  Segment.checked (readColumns 128 0x220e0702e0a20e0702d8a1ee0702d0a1ce0702c8a1ae0702c0a18e0702b8a16e0702b0a14e0702aca12e0702a4a10e0702a0a0ce070298a0ae070294a06e070290a02e07028c9fee0702889fae0702889f4e0702849f0e0702849eae0702849e6e0702849e0e0702849dae0702849d6e0702889d0e0702889cae07028c9c4e0702909bea516da985aea8169aa859aad162ac8400001e2e07036c9f8e07035ca0ae070354a18e07034ca26e070348a30e070344a3ce070340a46e07033ca4ee070338a58e070338a60e070338a68e070338a6ee070338a76e070338a7ce070338a82e07033ca88e07033ca8ce070340a92e070344a96e070344a9ae070348a9ee07034caa2e070350aa4e070354aa8e070358aaae07035caaae070364aace070368aace07036caace070374aaae070378aaae01aa3906a6e84f250aa4ed52a38aa0f154a24a9cf656218a98fc57a10a910258204a890a591fca7f13591f4a6b1f599f09667a1591e4562781581dc55c761569d4556741541d054a73176381c0d84f1d0dece0703492e7537e381c0ce481dce04e07032d107b383b81c0c9285b81c0c7288381c0c528a381c0c328cb81c0c028eb81c0be291381c0bc293381c0ba295b81c0b8298381c0b529ab81c0b329d381c0b029fb81c0ae2a2381c0ac2a4b81c0a92a7381c0a62a9381c0a42abb81c0a12adb81c09f2afb81c09c2b1b81c09a2b3b81c0982b5b81c0972b7381c0972b8b81c0972ba381c0962bbb81c0972bcb81c0972be381c0982bfb81c0992c0b81c09a2c1b81c09b2c3381c09d2c4381c09f2c5381c0a12c5b81c0a32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13451 :=
  Segment.checked (readColumns 128 0x234e0700cca2ee0700c4a28e0700c0a20e0700bca18e07021d0e2d384381c086430b0e06e0702190c2b37eb81c0b359a190c2b47bb81c0ca652cd6685428a95dce070369a0293698a45bc29173381c029276381c029278b81c02927b381c02927d381c02a27f381c02b280b81c02b282381c02c283b81c02d285381c02f286381c030287381c031287b81c033288b81c035289381c037289b81c038289b81c03b289b81c03d28a381c03f289b81c041289b81c044289b81c047289381c049288b81c04c288381c04f287b81c053286b81c056286381c05a285381c05e284b81c062283b81c066283381c06a282b81c06f282381c073281b81c078281381c07d280b81c082280381c08727fb81c08c27f381c09127eb81c09627eb81c09c27e381c0a127db81c0a727d381c0ad27c381c0b327b381c0b9279b81c0c1277381c0ca271b81c0da200000000000000000000000063a985a0a016ba745b89b1702685c8e0702649cce0702609d2e0702609d6e0702609dae0702649dee0702689e0e07026c9e4e0702709e6e0702789e8e0702809e8e0702889eae0702909eae07029c9e8e0702a89e8e0702b89e4e0702c49e0e0702d49dce0702e89d6e0702fc9cee0703189c8e070334a16ff70360a1ef31883a8620e0188b81c0dc288b81c0d8289381c0d4289381c0d1289381c0ce289381c0cb289381c0c8289381c0c5289381c0c2289381c0bf288b81c0bd288b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨104,112,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13443 :=
  Segment.checked (readColumns 128 0x89381c0b8288b81c0b5288381c0b3288381c0b1287b81c0af287381c0ad286b81c0ab286381c0a9285b81c0a7285381c0a5284b81c0a4284381c0a2283381c0a1282b81c0a0281b81c09f280b81c09e280381c09d27f381c09c27db81c09b27cb81c09b27b381c09b27a381c09b278b81c09b277381c09b276381c09b274b81c09c273381c09c271b81c09d2702745ba9e16ca7c5a8a116728c58ca515daa0401e2e07036c9f8e070360a0ae070354a18e07034ca24e070344a30e070340a3ce070338a46e070334a4ee070330a58e07032ca60e07032ca68e070328a6ee070328a76e070328a7ce070328a82e070328a88e070328a8ce07032ca92e07032ca96e070330a9ae070334a9ee070338aa2e07033caa6e070340aa8e070344aace070348aace070350aaee070354aaee07035caaee070360aaee070368aaee070370aace070374aace01aab8c6a8e71a93b06a0f11a73d8696fc1a44086890919fc4466d1d104da3853a8b14ea245388714da1853086176381c0d827a381c0d127d381c0ce27fb81c0cb282381c0c9284381c0c7286381c0c5288381c0c328a381c0c228c381c0c028eb81c0be290b81c0bc293381c0ba295381c0b8297b81c0b629a381c0b429cb81c0b229f381c0b02a1b81c0ad2a4381c0ab2a6b81c0a92a9381c0a62ab381c0a42adb81c0a12afb81c09f2b1b81c09d2b3381c09c2b4b81c09b2b6b81c09a2b8381c09a2b9381c09a2bab81c09a2bc381c09a2bdb81c09b2beb81c09c2bfb81c09d2c1381c09f2c2381c0a02c3381c0a22c3b81c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13113 :=
  Segment.checked (readColumns 128 0x232e0700dca2ce0700d4a26e0700d0a1ee0700c8a16e0702251231383b81c088440c0e04e070221102f37eb81c0b45a21d0e2e47b381c0ca652d16887438b55dce070369a02d3698b05bc2c173381c02c276381c02c278b81c02c27b381c02c27db81c02d27fb81c02d281b81c02e283381c02f284b81c030286381c031287381c032288381c034289381c03528a381c03728b381c03928bb81c03a28c381c03c28cb81c03f28cb81c04128cb81c04328cb81c04628cb81c04828c381c04b28c381c04e28bb81c05128ab81c054289b81c057288b81c05b287b81c05f286b81c063286381c067285381c06b284381c06f283381c074282b81c078281b81c07d281381c082280381c08727fb81c08c27eb81c09127e381c09627db81c09b27d381c0a127c381c0a727bb81c0ad27ab81c0b3279b81c0b9278b81c0c1276b81c0ca271b81c0da200000000000000000000000000642b05a2a616c28c5bca1171381c09f272381c09f273381c09e274381c09e275381c09f276381c09f276b81c0a0277381c0a2277b81c0a3278381c0a5278b81c0a7278b81c0aa278b81c0ad278381c0b0277b81c0b3277381c0b7276381c0bc274b81c0c1273b81c0c7272381c0ce27036061af31873ac61ce0187b81c0dc288381c0d8288381c0d5288b81c0d1288b81c0ce289381c0cb289381c0c8289381c0c5289381c0c2289381c0bf289381c0bd289381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨104,112,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13269 :=
  Segment.checked (readColumns 128 0x86b81c0ba286b81c0b8286381c0b6285b81c0b4285381c0b2285381c0b0284b81c0ae284381c0ac283b81c0ab283381c0a9282b81c0a7281b81c0a6281381c0a5280381c0a427fb81c0a327eb81c0a227db81c0a127cb81c0a027bb81c0a027a381c09f279381c09f277b81c09f276381c09f275381c0a0273b81c0a0272381c0a12702845bca216da8c5aea5169298598a91622b040001e2e07036c9fae07035ca0ae070354a1ae07034ca26e070344a32e070340a3ee07033ca48e070334a52e070334a5ae070330a62e07032ca6ae07032ca72e07032ca78e07032ca80e07032ca86e07032ca8ce07032ca90e070330a96e070330a9ae070334aa0e070338aa4e07033caa6e07033caaae070340aaee070348ab0e07034cab2e070350ab2e070358ab4e07035cab4e070364ab4e070368ab2e070370ab2e070378ab0e01abb906ace81aabb46a6f21a8bdc69cfd1a5c0868f091a14486751c4ca3c9388b14ea2453a8714e2145368414ca0c52a84176381c0d727ab81c0d127db81c0cd280381c0ca282b81c0c8284b81c0c6286b81c0c4288b81c0c228ab81c0c028d381c0be28f381c0bc291381c0bb293b81c0b9296381c0b7298b81c0b529b381c0b329db81c0b12a0381c0af2a2b81c0ad2a5381c0ab2a7b81c0a92aa381c0a62ac381c0a42aeb81c0a22b0b81c0a02b2b81c09e2b4b81c09d2b6381c09c2b7b81c09c2b9381c09b2bab81c09b2bc381c09b2bd381c09c2beb81c09c2c0381c09d2c1381c09e2c2381c09f2c3381c0a12c4381c0a32c5381c0a52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 13132 :=
  Segment.checked (readColumns 128 0x8cb81c03428b381c032289b81c031287b81c030285b81c087438b8e0ee07021d0e2d381381c086430b0dfae0702cd6686430ad1ece07032994b359a190c2b577381c0da680a8da62916e8a45cce0700a49d8e0700a49e2e0700a49ece0700a49f4e0700a89fce0700a8a04e0700aca0ae0700b0a10e0700b4a16e0700b8a1ae0700bca1ee0700c4a22e0700c8a26e0700d0a28e0700d8a2ae0700e0a2ce0700e8a2ee0700f0a2ee0700f8a2ee070100a2ee07010ca2ee070118a2ce070120a2ae07012ca2ae070138a26e070148a22e070154a20e070164a1ce070170a18e070180a16e070190a12e0701a4a10e0701b4a0ce0701c4a0ae0701d8a06e0701eca04e070200a02e070214a00e0702289fee07023c9fae0702509f8e0702689f6e0702809f4e0702949f2e0702ac9eee0702c89eae0702e09e4e0703009dce0703249c6e0703688000000000000000000000000018aac167a985aca216e2805c09f171b81c09e272b81c09d274381c09d274b81c09e275b81c09e276381c0a0277381c0a1277b81c0a2277b81c0a4278381c0a7278381c0a9278381c0ac277b81c0af277381c0b3276b81c0b7275b81c0bb274b81c0c0273381c0c6272381c0ce270360610f6184bb8614e3185b81c0de286381c0da286381c0d7286b81c0d3286b81c0d0287381c0cd287381c0ca287381c0c7287381c0c5287381c0c2287381c0bf287381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨96,112,192,224,77824,98304⟩ := (cutF 88064 (cutA 104 (cutB 208 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutB 208 (cutF 82944 b4_ok b5_ok) (cutF 82944 b6_ok b7_ok))) (cutA 104 (cutB 208 (cutF 93184 b8_ok b9_ok) (cutF 93184 b10_ok b11_ok)) (cutB 208 (cutF 93184 b12_ok b13_ok) (cutF 93184 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
