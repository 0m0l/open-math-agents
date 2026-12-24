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
def b0 : Box := ⟨96,104,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13914 :=
  Segment.checked (readColumns 128 0x22ee0702cca2ee0702c4a2ce0702bca2ce0702b0a2ae0702a8a2ae0702a0a28e070298a26e070290a24e070288a22e070280a20e070278a1ce070274a1ae07026ca16e070268a14e070264a10e07025ca0ce070258a08e070254a04e070254a00e0702509fae07024c9f6e07024c9f0e07024c9eae07024c9e6e07024c9e0e07024c9dae07024c9d4e07024c9cee07024c9c8e0702509c09416e2545ac9516725858c9715f2605dae070375669d37cb81c0d9281381c0d6284b81c0d4288381c0d128ab81c0cf28db81c0cd28fb81c0cb292381c0c9294381c0c7296381c0c6298381c0c529a381c0c429bb81c0c429d381c0c429eb81c0c32a0381c0c42a1b81c0c42a2b81c0c52a4381c0c52a5381c0c62a6381c0c72a7381c0c82a7b81c0c92a8b81c0cb2a9381c0cc2a9b81c0ce2a9b81c0d02aa381c0d22aa381c0d32aa381c0d52aa381c0d72aa381c0d92a9b81c0db2a9381c0dd2a8b806a0e31a73a0698ed1a53c868ef81a23f86810519dc3466718100000074381c0da278b81c0d327bb81c0cf27db81c0cd27fb81c0cb281b81c0c9283b81c0c8285b81c0c6287b81c0c5289b81c0c428bb81c0c228db81c0c028fb81c0bf292381c0bd294b81c0bb297381c0b9299b81c0b729c381c0b529eb81c0b32a1381c0b02a3b81c0ae2a5b81c0ab2a8381c0a82aa381c0a52ac381c0a32ae381c0a02b0381c09f2b1b81c09d2b3381c09d2b4b81c09c2b6381c09c2b7b81c09c2b8b81c09c2ba381c09d2bb381c09d2bcb81c09e2bdb81c0a02beb81c0a12bfb81c0a32c0b81c0a52c1b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12848 :=
  Segment.checked (readColumns 128 0x22ce0700f0a24e0700e8a1ee0700e4a16e0700e0a0ee07022d1636381381c08b458d4dfae070229143437bb81c0b55aa291434477b81c0d66b32d96b55aa291433671b81a63226e0c85cce0700c89d8e0700c89e4e0700c89eee0700c89f6e0700c8a00e0700cca08e0700cca10e0700d0a16e0700d4a1ce0700d8a22e0700dca28e0700e4a2ce0700e8a30e0700f0a34e0700f4a38e0700fca3ae070104a3ee07010ca40e070114a42e07011ca42e070128a44e070130a44e07013ca44e070148a42e070154a40e070160a3ae07016ca36e070178a32e070188a2ce070198a26e0701a8a20e0701b8a1ce0701c8a16e0701d8a10e0701e8a0ce0701fca08e07020ca02e0702209fee0702349fae0702489f6e07025c9f4e0702709f0e0702889ece07029c9e8e0702b49e4e0702cc9e2e0702e89dce0703049d6e0703249cae07035880000000000000000000000000018eb2168aac5b0a716f2945c4e0702909c8e07028c9cce07028c9d0e07028c9d2e07028c9d6e0702909d8e0702949dae0702989dce0702a09dee0702a89dee0702b09dee0702bc9dee0702c89dce0702d49dae0702e09d6e0702f49d2e0703049cee07031c9c8e070334a0d0270358a1cf41883ac622e1189381c0dc289b81c0d928a381c0d528ab81c0d128ab81c0ce28b381c0cb28b381c0c728bb81c0c428bb81c0c128bb81c0be28c381c0bb28c381c0b928bb81c0b62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨96,104,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13735 :=
  Segment.checked (readColumns 128 0x226e0702d8a26e0702d0a24e0702c4a24e0702bca22e0702b4a20e0702aca20e0702a4a1ee07029ca1ce070294a1ae07028ca18e070284a14e070280a12e07027ca0ee070274a0ce070270a08e07026ca04e070268a00e0702649fce0702609f8e07025c9f2e07025c9eee07025c9e8e07025c9e4e07025c9dee07025c9d8e07025c9d2e07025c9cce07025c9c6e0702609c09816e2645b09a168a6c5929c160a745729f177381c0dd27d381c0d9281b81c0d6285381c0d4288b81c0d128b381c0cf28e381c0cd290b81c0cb292b81c0ca295381c0c9297381c0c7299381c0c729ab81c0c629cb81c0c529e381c0c529fb81c0c52a1381c0c52a2b81c0c62a3b81c0c62a5381c0c72a6381c0c82a7381c0c92a8381c0ca2a8b81c0cb2a9b81c0cc2aa381c0cd2aab81c0cf2ab381c0d12ab381c0d22abb81c0d42abb81c0d62ab381c0d82ab381c0da2aab81c0dc2aab81c0de2aa3846a4e51a8ba869eee1a6bd0694f91a3bfc6870619f43866f18100000074b81c0d9279381c0d227bb81c0ce27e381c0cc280381c0c9282b81c0c8284381c0c6286381c0c5288381c0c328a381c0c228c381c0c028e381c0bf290b81c0bd292b81c0bb295381c0b9297b81c0b829a381c0b629cb81c0b429f381c0b22a2381c0b02a4b81c0ae2a6b81c0ab2a9381c0a92abb81c0a62adb81c0a42afb81c0a22b1381c0a12b2b81c09f2b4b81c09e2b6381c09e2b7b81c09d2b8b81c09d2ba381c09d2bbb81c09e2bcb81c09e2bdb81c09f2bf381c0a12c0381c0a22c1381c0a42c2381c0a62c3381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12838 :=
  Segment.checked (readColumns 128 0x22ae0700e4a24e0700dca1ee0700d8a16e0700d4a0ee0702291433381381c089448c8dfae070225123237bb81c0b55aa251231477b81c0d56ab2994b45a2211030671b81a62f26d8bc5cae0700bc9d8e0700bc9e2e0700bc9ece0700bc9f6e0700bc9fee0700c0a06e0700c0a0ee0700c4a14e0700c8a1ae0700cca20e0700d0a26e0700d8a2ae0700dca2ee0700e4a32e0700e8a34e0700f0a38e0700f8a3ae070100a3ce070108a3ce070114a3ee07011ca3ee070128a3ee070130a3ce07013ca3ce070148a38e070154a34e070160a30e070170a2ce070180a26e07018ca22e07019ca1ce0701aca18e0701bca14e0701d0a10e0701e0a0ce0701f4a08e070208a04e070218a00e07022c9fce0702409f8e0702589f4e07026c9f2e0702809eee0702989ece0702b09e8e0702c89e4e0702e09dee0703009d8e0703209cae070354800000000000000000000000000188b1167aa85aea616ea905c0a3171b81c0a2272b81c0a1273b81c0a2274381c0a2275381c0a3275b81c0a4276381c0a5276b81c0a7277381c0a9277381c0ab277381c0ae277381c0b1276b81c0b4276381c0b8275b81c0bc274b81c0c1273b81c0c6272381c0cd270358612f61863b861ae3187381c0de287b81c0da288381c0d7288381c0d3288b81c0d0289381c0cd289381c0ca289b81c0c7289b81c0c4289b81c0c1289b81c0be289b81c0bb289b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨96,104,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14151 :=
  Segment.checked (readColumns 128 0x89b81c0b6289b81c0b4289b81c0b1289381c0af289381c0ad288b81c0aa288b81c0a8288381c0a6287b81c0a4287b81c0a2287381c0a0286381c09f285b81c09d285381c09b284381c09a283b81c099282b81c097281b81c096280b81c09527fb81c09427eb81c09427db81c09327cb81c09227b381c092279b81c091278b81c091277381c091275b81c091274381c091272b81c0922702485ba9216c24c5a093163a5058094176b81c0dd5b25cdf2e070365569d381381c0d6285381c0d3288381c0d028b381c0cd28db81c0cb290381c0c8292b81c0c6295381c0c4297381c0c2299381c0c129ab81c0c029cb81c0bf29e381c0bf29fb81c0be2a1381c0be2a2b81c0bf2a3b81c0bf2a5381c0c02a6381c0c02a7381c0c12a8381c0c22a9381c0c42a9b81c0c52aab81c0c72ab381c0c92abb81c0ca2abb81c0cc2ac381c0ce2ac381c0d02ac381c0d22ac381c0d52ac381c0d72abb81c0d92ab381c0db2ab381c0dd2aa3806a6e41a8ba469eee1a6bcc694f81a3bf86870519fc34671161000073b81c0d9278381c0d127ab81c0cd27cb81c0cb27eb81c0c9280b81c0c7282381c0c6284381c0c5285b81c0c4287381c0c2289381c0c128b381c0c028d381c0bf28f381c0be291b81c0bc294381c0bb296b81c0b9299381c0b829bb81c0b629eb81c0b42a1381c0b22a3b81c0b02a6381c0ae2a8b81c0ac2aab81c0aa2ad381c0a82aeb81c0a62b0381c0a52b2381c0a32b3b81c0a22b5381c0a22b6381c0a12b7b81c0a12b9381c0a12ba381c0a22bbb81c0a22bcb81c0a32bdb81c0a42beb81c0a62bfb81c0a82c0b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12789 :=
  Segment.checked (readColumns 128 0x228e0700f4a22e0700f0a1ce0700e8a14e0700e4a0ce0702311838380b81c08c460dcdf8e07022d163637b381c0b65b22d1635477b81c0d66b32d96b55aa291434671b81a63326e0cc5cae0700cc9d8e0700cc9e2e0700cc9ece0700cc9f6e0700cc9fee0700cca06e0700d0a0ee0700d4a16e0700d4a1ce0700d8a22e0700dca2ae0700e0a2ee0700e8a34e0700eca38e0700f4a3ce0700fca3ee070100a42e070108a44e070114a46e07011ca48e070124a4ae070130a4ce070138a4ce070144a4ce070150a4ae07015ca46e070168a42e070174a3ce070184a36e070190a30e0701a0a2ae0701b0a24e0701c0a1ee0701d0a18e0701e4a12e0701f4a0ee070208a08e07021ca04e07022c9fee0702409fae0702589f6e07026c9f2e0702809ece0702989e8e0702b09e4e0702c89e0e0702e49dce0703009d4e070324a5f2272381c0d5399c606631419844865d0f1964386550c19442c64b0b19142c63f0c18d438400000000000000000019ab216b2b85b8ab1702a85c4e0702a49c8e0702a09cae0702a49cee0702a49d0e0702a89d2e0702ac9d2e0702b49d4e0702bc9d4e0702c49d4e0702d09d4e0702dc9d4e0702e89d2e0702f89cee0703089cce0703209c8e0703389c0d7181be460eef184390614e0185b81c0db286b81c0d8287381c0d4287b81c0d1288381c0ce288b81c0ca288b81c0c7289381c0c4289381c0c1289b81c0be289b81c0bc289b81c0b92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨96,104,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13963 :=
  Segment.checked (readColumns 128 0x87b81c0b9287381c0b7287381c0b4287381c0b2286b81c0b0286b81c0ad286381c0ab286381c0a9285b81c0a7285381c0a5284b81c0a3284381c0a2283b81c0a0282b81c09f282381c09e281b81c09c280b81c09b27fb81c09a27eb81c09927db81c09827cb81c09727bb81c09727ab81c096279381c096278381c095276b81c095275381c095273b81c095272381c0962702585bc9616ca5c5a697165a605869915e2685dce0703755e9f37d381c0d9281b81c0d6285b81c0d3288b81c0d028bb81c0ce28eb81c0cc291381c0c9293381c0c8295b81c0c6297b81c0c4299b81c0c329bb81c0c229d381c0c129f381c0c12a0b81c0c12a2381c0c02a3b81c0c12a4b81c0c12a6381c0c22a7381c0c22a8381c0c32a9381c0c42aa381c0c52ab381c0c72abb81c0c82ac381c0ca2acb81c0cc2ad381c0ce2ad381c0cf2ad381c0d12ad381c0d32ad381c0d62ad381c0d82ad381c0da2acb81c0dc2ac381c0de2abb886aae61aa3ac6a4ef1a83d469afa1a540068d071a0c3c677181000074381c0d8278b81c0d127b381c0cc27db81c0c927f381c0c7281381c0c6283381c0c4284b81c0c3286b81c0c1288381c0c028a381c0bf28c381c0be28e381c0bd290381c0bc292381c0ba294b81c0b9297381c0b8299b81c0b629cb81c0b529fb81c0b32a2381c0b22a4b81c0b02a7381c0ae2a9b81c0ac2ac381c0aa2ae381c0a82b0381c0a72b1b81c0a62b3381c0a52b4b81c0a42b6381c0a32b7b81c0a32b9381c0a22bab81c0a22bbb81c0a32bcb81c0a32be381c0a42bf381c0a52c0381c0a62c1381c0a82c2381c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12495 :=
  Segment.checked (readColumns 128 0x8a381c03a288b81c039286b81c037285381c036283381c08b458d4e02e070229143437e381c0b55aa29143347b381c0b55aa251232477b81c0d66a0c4dc6e0698c09b630172b81c030275b81c030278b81c03027b381c03027d381c03027f381c030281381c031283381c032285381c032286b81c033288381c03428a381c03528b381c03728cb81c03828db81c03a28e381c03c28f381c03e28fb81c040290381c042290b81c044291381c046291381c049291b81c04b291b81c04e291381c051290b81c05428fb81c05728eb81c05b28d381c05e28c381c06228ab81c066289b81c06a288381c06e286b81c072285b81c077284381c07b283381c080282381c085281381c08a27fb81c08f27eb81c09427db81c09927cb81c09f27c381c0a527b381c0aa27a381c0b1278b81c0b7277b81c0bf275b81c0c8272b81c0d52093c8464d1e1924706431c10000000000000000000000000662c45aaac16daa85c0a8171381c0a7271b81c0a7272b81c0a7273381c0a8273b81c0a9274381c0aa274b81c0ac274b81c0ae275381c0b0275381c0b3275381c0b6274b81c0b9274381c0bd273b81c0c2272b81c0c7271b81c0cd2703584200f5181ba060ae1183b81c0dd284381c0da284b81c0d6285381c0d3285b81c0d0286381c0cd286b81c0ca286b81c0c7287381c0c4287381c0c1287b81c0be287b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨104,112,224,240,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13972 :=
  Segment.checked (readColumns 128 0x22ce0702d4a2ce0702cca2ae0702c0a2ae0702b8a2ae0702b0a28e0702a4a26e07029ca26e070294a24e07028ca22e070284a20e07027ca1ee070278a1ae070270a18e07026ca14e070264a12e070260a0ee07025ca0ae070258a06e070254a02e0702509fee07024c9fae0702489f4e0702489eee0702489eae0702449e4e0702449dee0702449d8e0702449d2e0702489cce0702489c6e0702489be9316da4c5aa941662545889615e25c5e0e070371629c37db81c0d9282381c0d6285b81c0d3288b81c0d028bb81c0ce28e381c0cc290b81c0ca293381c0c8295381c0c6297381c0c5299381c0c429ab81c0c329cb81c0c329e381c0c229fb81c0c22a1381c0c22a2381c0c32a3b81c0c32a4b81c0c42a6381c0c52a7381c0c62a7b81c0c72a8b81c0c82a9b81c0c92aa381c0cb2aab81c0cd2ab381c0ce2ab381c0d02ab381c0d22ab381c0d42ab381c0d62ab381c0d82aab81c0da2aab81c0dc2aa381c0de2a9b846a2e51a83a869cef1a5bd0690fa1a2c006830719e43c6671b10000075381c0d8279381c0d227bb81c0cf27db81c0cc27fb81c0ca281b81c0c9283b81c0c7285381c0c6287381c0c5289381c0c328b381c0c228d381c0c028f381c0be291381c0bd293b81c0bb296381c0b9298b81c0b729b381c0b529db81c0b32a0b81c0b02a3381c0ae2a5381c0ab2a7b81c0a82aa381c0a62ac381c0a32ae381c0a12afb81c09f2b1381c09e2b2b81c09d2b4381c09c2b5b81c09c2b7381c09c2b8b81c09c2b9b81c09d2bb381c09e2bc381c09f2bd381c0a02be381c0a22bf381c0a42c0381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12797 :=
  Segment.checked (readColumns 128 0x8c381c03e28ab81c03c289381c03b287381c039285381c038283381c08c460dce02e07022d163637e381c0b65b22d163547b381c0b55aa291434477381c0d9690ccda83316f8cc5cce0700c89dae0700c89e4e0700c89eee0700cc9f6e0700cca00e0700cca08e0700d0a10e0700d4a16e0700d4a1ee0700d8a22e0700e0a28e0700e4a2ce0700e8a32e0700f0a34e0700f8a38e0700fca3ce070104a3ee07010ca40e070114a42e070120a44e070128a44e070134a44e07013ca44e070148a44e070154a40e070160a3ce07016ca38e07017ca32e070188a2ce070198a26e0701a8a22e0701b8a1ce0701c8a16e0701d8a12e0701eca0ce0701fca08e070210a02e0702249fee0702349fae0702489f6e0702609f2e0702749eee0702889ece0702a09e8e0702b89e4e0702d09e0e0702ec9dae0703089d4e07032c9c4e0703688000000000000000000000000000190b4169ab45b4aa1702a05c4e07029c9c8e0702989cce0702989d0e0702989d2e0702989d6e07029c9d8e0702a49dae0702a89dae0702b09dce0702b89dce0702c49dce0702cc9dae0702dc9d8e0702e89d6e0702f89d2e07030c9cce0703209c6e07033ca0efe70364a1af11873a061ee0188381c0db288b81c0d8289381c0d4289b81c0d028a381c0cd28ab81c0ca28ab81c0c628ab81c0c328b381c0c028b381c0bd28b381c0bb28b381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨104,112,224,240,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 13792 :=
  Segment.checked (readColumns 128 0x89381c0b8289381c0b5288b81c0b3288b81c0b1288381c0ae288381c0ac287b81c0aa287381c0a8286b81c0a6286b81c0a4286381c0a2285381c0a1284b81c09f284381c09e283381c09c282381c09b281b81c09a280b81c09927fb81c09827eb81c09727db81c09627cb81c09627b381c09627a381c095278b81c095277381c095275b81c095274381c096273381c096271b81c09626fa5c5b69716b2605a099163a6857e9b15ba785e2e0703709f8e070360a08e070354a18e07034ca24e070340a30e070338a3ae070330a44e07032ca4ee070324a56e070320a5ee070318a66e070318a6ee070314a74e070310a7ce070310a82e070310a88e070310a8ce070310a92e070314a96e070318a9ce070318aa0e07031caa4e070320aa6e070324aaae07032caace070330aaee070338ab0e07033cab0e070344ab2e07034cab2e070354ab2e07035cab0e070364ab0e07036caaee070374aace01aab886a8e71a93ac6a0f01a73d8696fb1a44046890819fc4066f1b10000075b81c0d7279b81c0d127c381c0cd27e381c0cb280381c0c9282381c0c7284381c0c6286381c0c4287b81c0c3289b81c0c128bb81c0c028db81c0be28fb81c0bd292381c0bb294b81c0b9297381c0b7299b81c0b629c381c0b429eb81c0b22a1381c0b02a4381c0ae2a6381c0ab2a8b81c0a92ab381c0a72ad381c0a42af381c0a22b1381c0a12b2b81c0a02b4381c09f2b5b81c09e2b7381c09e2b8b81c09e2b9b81c09e2bb381c09e2bc381c09f2bdb81c0a02beb81c0a12bfb81c0a22c0b81c0a42c1b81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12782 :=
  Segment.checked (readColumns 128 0x8c381c03b28ab81c039289381c038287381c036285381c08b458d4e0ce0702291434380b81c08a450ccdf8e0702d56a89448c91ece07032d96b55aa251231577381c0da688c4da83016f8c05cce0700bc9d8e0700bc9e2e0700bc9ece0700c09f6e0700c09fee0700c0a06e0700c4a0ee0700c8a16e0700c8a1ce0700cca20e0700d4a26e0700d8a2ae0700dca2ee0700e4a32e0700eca36e0700f4a38e0700f8a3ae070104a3ce07010ca3ee070114a3ee07011ca3ee070128a3ee070134a3ee07013ca3ce070148a3ae070154a34e070164a30e070170a2ce070180a26e070190a22e07019ca1ee0701b0a18e0701c0a14e0701d0a10e0701e0a0ce0701f4a06e070208a02e07021ca00e0702309fce0702449f8e0702589f4e07026c9f0e0702849eee07029c9eae0702b09e6e0702cc9e2e0702e89dee0703049d6e0703289c4e070368800000000000000000000000000018cb4168ab45b0a916f29c5c0a6172381c0a5272b81c0a5273b81c0a5274b81c0a5275381c0a6275b81c0a8276381c0a9276b81c0ab276b81c0ad276b81c0b0276b81c0b3276381c0b6275b81c0ba275381c0be274381c0c2273381c0c8271b81c0cf270364612f41853ac616e1186381c0dd286b81c0d9287381c0d6287b81c0d2288381c0cf288381c0cc288b81c0c9288b81c0c6289381c0c3289381c0c0289381c0bd289381c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨104,112,240,256,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14194 :=
  Segment.checked (readColumns 128 0x224e0702e0a24e0702d8a22e0702cca22e0702c4a22e0702b8a20e0702b0a20e0702a8a1ee0702a0a1ee070294a1ce07028ca1ae070284a18e070280a16e070278a14e070270a10e07026ca0ee070264a0ae070260a08e07025ca04e070258a00e0702549fce0702509f8e07024c9f4e0702489f0e0702449eae0702449e6e0702409e0e0702409dae0702409d4e0702409cee0702409c8e0702409c09116e2445ac9116724858c9215f24c5e0e070371689637e381c0d854a70e08e070354a16e070348a24e07033ca30e070330a3ae070328a44e07031ca4ee070314a56e07030ca5ee070304a66e070300a6ee0702fca74e0702f8a7ce0702f4a82e0702f4a88e0702f4a8ce0702f4a92e0702f8a96e0702f8a9ce0702fcaa0e070300aa4e070304aa8e070308aaae070310aaee070314ab0e07031cab2e070324ab2e07032cab4e070334ab4e07033cab4e070344ab4e07034cab4e070354ab2e070360ab2e070368ab0e070370aaee01ab3886a8e61a9bac6a2f01a73d4696fb1a44046890819fc406711a100074b81c0d6278381c0d027ab81c0cc27cb81c0ca27eb81c0c8280381c0c6282381c0c5283b81c0c4285381c0c3286b81c0c2288b81c0c128a381c0c028c381c0be28e381c0bd290b81c0bc293381c0ba295381c0b9298381c0b829ab81c0b629db81c0b42a0b81c0b32a3381c0b12a5b81c0ae2a8381c0ac2aab81c0aa2acb81c0a82ae381c0a72b0381c0a52b1b81c0a42b3381c0a32b4b81c0a22b6381c0a22b7381c0a22b8b81c0a22ba381c0a22bb381c0a32bc381c0a42bd381c0a52beb81c0a62bfb81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12837 :=
  Segment.checked (readColumns 128 0x22ce070100a26e0700f8a20e0700f0a1ae0700eca12e0702351a3a382b81c08c460e0e02e070231183737db81c0b65b22d163647ab81c0cb65ad96c8b458d55dae070369a23536a0d05be34173381c033276381c033278b81c03327b381c03327db81c03327fb81c034281b81c034283b81c035285381c036287381c037288b81c03828a381c03928bb81c03a28d381c03c28e381c03d28f381c03f290381c041290b81c043291b81c045292381c047292b81c049292b81c04c293381c04e293381c051293381c054292b81c057291b81c05a290b81c05e28f381c06128e381c06528cb81c06928ab81c06c289381c071287b81c075286381c079284b81c07e283b81c082282381c087280b81c08c27fb81c09127eb81c09627d381c09b27c381c0a127b381c0a727a381c0ac279381c0b3278381c0ba276b81c0c1274b81c0cb299c75c4e070368e6915199c486630f197c3065d0a19642465507193c1c64b0619141c63f0818dc2462b0e100000000000000000067ad45aeb016eab85c0ac171b81c0ac272381c0ac272b81c0ac273b81c0ad274381c0ae274381c0af274b81c0b1274b81c0b3275381c0b6274b81c0b9274b81c0bc274381c0c0273b81c0c4272b81c0c9271b81c0d0270364604f6182bb460ee2184381c0de285381c0da285b81c0d7286381c0d3286b81c0d0287381c0cd287b81c0ca288381c0c7288381c0c4288b81c0c1288b81c0be289381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨104,112,240,256,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13995 :=
  Segment.checked (readColumns 128 0x21ae0702eca1ae0702e0a1ae0702d8a1ae0702d0a18e0702c4a18e0702bca16e0702b4a16e0702aca14e0702a4a14e07029ca12e070294a10e07028ca0ee070284a0ce070280a08e070278a06e070274a02e070270a00e0702689fce0702649f8e0702609f4e07025c9f0e07025c9ece0702589e8e0702549e2e0702549dee0702509d8e0702509d2e0702509cee0702509c8e0702509c09516ea545b0961692585929716126057499178b81c0dc56a7cdf8e070360a0ae070354a18e070348a26e070340a32e070334a3ce07032ca46e070324a50e07031ca58e070314a62e07030ca6ae070308a70e070304a78e070300a7ee070300a84e0702fca8ae0702fca90e0702fca96e070300a9ae070300aa0e070304aa4e070308aa8e07030caace070310ab0e070314ab2e07031cab4e070324ab6e070328ab8e070330ab8e070338ab8e070340abae070348abae070350ab8e070358ab8e070364ab6e07036cab4e070374ab2e01ac3906aee81aabb46a6f21a8bdc69cfd1a5c0c68f0a1a14486771b100075381c0d6278b81c0cf27b381c0cb27db81c0c927f381c0c6281381c0c5282b81c0c3284381c0c2286381c0c1287b81c0c0289b81c0bf28b381c0bd28d381c0bc28f381c0bb291381c0ba293b81c0b9296381c0b7298b81c0b629bb81c0b529eb81c0b32a1b81c0b22a4381c0b02a6b81c0ae2a9381c0ac2abb81c0aa2adb81c0a92afb81c0a72b1381c0a62b2b81c0a52b4381c0a42b5b81c0a32b7381c0a32b8b81c0a32ba381c0a32bb381c0a32bcb81c0a42bdb81c0a42beb81c0a52bfb81c0a72c0b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12556 :=
  Segment.checked (readColumns 128 0x8ab81c03d289b81c03b288381c03a286b81c038284b81c08c460dce0ae07022d1635380b81c08a450d0df6e0702d56a8a450cd1eae07032d96b55aa251232576b81c0da688c8da63116f0c45cce0700c09d8e0700c09e2e0700c09ece0700c09f4e0700c09fce0700c4a04e0700c4a0ce0700c8a14e0700cca1ae0700d0a20e0700d4a26e0700d8a2ce0700dca32e0700e4a36e0700e8a3ae0700f0a3ce0700f8a3ee070100a42e070108a44e070110a44e07011ca46e070124a46e070130a46e070138a46e070144a42e070150a3ee070160a3ae07016ca36e07017ca30e070188a2ae070198a26e0701a8a20e0701b8a1ae0701cca16e0701dca10e0701f0a0ce070200a08e070214a02e0702289fee07023c9fae0702509f6e0702689f2e07027c9eee0702949eae0702ac9e6e0702c89e2e0702e49dce0703009d4e0703289c4e070368a5b1e19646c6551919445864d1519244c6451318f44c6311610000000000000000000000672d05acaf16e2b45c0ab171381c0ab272381c0aa272b81c0ab273381c0ac273b81c0ad274381c0ae274381c0b0274b81c0b2274b81c0b5274b81c0b8274381c0bb273b81c0bf273381c0c4272b81c0c9271b81c0cf27036441fcf3180b98606e0182b81c0dc283b81c0d9284381c0d5284b81c0d2285381c0cf285b81c0cc285b81c0c9286381c0c6286381c0c3286b81c0c0286b81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨96,104,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13546 :=
  Segment.checked (readColumns 128 0x87b81c0b9287381c0b7287381c0b4286b81c0b2286381c0b0286381c0ae285b81c0ac285381c0aa284b81c0a8284381c0a6283b81c0a5283381c0a3282381c0a2281b81c0a1280b81c0a0280381c09f27f381c09d27e381c09d27d381c09c27c381c09b27ab81c09b279b81c09b278381c09b277381c09b275b81c09b274381c09b272b81c09c271b81c09c2702745b89d16c2785a49f165a84586a315ca9441dce0703709f4e070364a06e070358a16e07034ca22e070344a2ee07033ca3ae070338a44e070330a4ee07032ca56e070328a5ee070324a66e070320a6ee07031ca76e07031ca7ce07031ca82e07031ca88e07031ca8ee07031ca92e070320a98e070320a9ce070324aa0e070328aa4e07032caa8e070330aaae070334aaee070338aaee070340ab0e070348ab2e07034cab2e070354ab2e07035cab2e070364ab0e07036cab0e070374aaee01ab3886aae61a9bac6a4f01a83d469afa1a540068d071a0c3c67518100000074b81c0d9279381c0d127c381c0cd27eb81c0ca281381c0c8283381c0c6285381c0c4287381c0c3289381c0c128b381c0c028d381c0be28f381c0bd291381c0bb293b81c0b9296381c0b8298b81c0b629b381c0b429db81c0b32a0381c0b12a2b81c0af2a5381c0ad2a7b81c0ab2aa381c0a92acb81c0a72aeb81c0a52b0b81c0a32b2b81c0a22b4381c0a12b5b81c0a02b7381c09f2b8b81c09f2ba381c09f2bbb81c09f2bcb81c09f2be381c0a02bf381c0a02c0381c0a12c1b81c0a32c2b81c0a42c3b81c0a62c4381c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12821 :=
  Segment.checked (readColumns 128 0x8ab81c036289381c034287b81c033285b81c032283b81c089448c4e04e070221103037eb81c0b45a221102f47bb81c0b45a21d0e2e477b81c0d6698b4dc6e0690b49b62c172b81c02c275b81c02c278b81c02c27b381c02c27d381c02c27fb81c02d281b81c02e283381c02e285381c02f286b81c030287b81c031289381c03328a381c03428b381c03628bb81c03828cb81c03928d381c03b28db81c03d28e381c04028e381c04228e381c04428e381c04728e381c04a28e381c04c28db81c04f28cb81c05328bb81c05628ab81c05a289b81c05d288b81c061287b81c065286b81c069285b81c06d284b81c072283b81c076282b81c07b282381c080281381c084280381c08a27fb81c08f27eb81c09427e381c09927d381c09f27cb81c0a527bb81c0aa27ab81c0b1279b81c0b7278b81c0bf276b81c0c8273381c0d52000000000000000000000000000612c459ca916aa945b6a31702885c4e0702849c8e0702809cce0702809d0e0702849d2e0702889d6e07028c9d8e0702909d8e0702989dae0702a09dae0702a89dae0702b49dae0702c09d8e0702cc9d6e0702dc9d4e0702ec9d0e0703009cce0703189c8e0703309c0d61813f060cf2184398612e0185381c0dc285b81c0d9286381c0d5286b81c0d2286b81c0cf287381c0cc287381c0c9287b81c0c6287b81c0c3287b81c0c1287b81c0be287b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨96,104,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13765 :=
  Segment.checked (readColumns 128 0x214e0702f0a14e0702e8a12e0702e0a12e0702d4a12e0702cca10e0702c4a10e0702bca0ee0702b4a0ce0702aca0ce0702a4a0ae07029ca08e070294a04e070290a02e07028ca00e0702849fce0702809fae07027c9f6e0702789f2e0702749eee0702709eae07026c9e6e07026c9e2e0702689dce0702689d8e0702689d2e0702689cee0702689c8e0702689c09a16ea6c5b29b16a27059c9d16327857a9f15aa885dce0703749f6e070364a08e070358a16e07034ca24e070344a30e070338a3ce070330a46e070328a50e070324a58e07031ca62e070318a6ae070314a70e070310a78e07030ca7ee07030ca86e070308a8ce070308a92e070308a96e07030ca9ce07030caa0e070310aa4e070314aa8e070318aace07031cab0e070320ab2e070324ab4e07032cab6e070334ab8e07033cab8e070340abae070348abae070350abae070358ab8e070364ab8e07036cab6e070374ab4e01acb8c6b0e81ab3b06a8f11a93d869efc1a6408693091a244067b191000074381c0d8278b81c0d027bb81c0cb27e381c0c8280381c0c6282381c0c4283b81c0c2285b81c0c1287381c0c0289381c0be28ab81c0bd28cb81c0bc28eb81c0bb290b81c0b9293381c0b8295b81c0b7298381c0b629ab81c0b529db81c0b32a0381c0b22a3381c0b12a5b81c0af2a8b81c0ad2aab81c0ac2ad381c0aa2af381c0a92b1381c0a82b2b81c0a72b4b81c0a62b6381c0a52b7b81c0a42b9381c0a42bab81c0a42bbb81c0a32bd381c0a42be381c0a42bfb81c0a52c0b81c0a62c1b81c0a72c2b81c0a92c3b81c0aa2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12444 :=
  Segment.checked (readColumns 128 0x226e0700e0a20e0700d8a1ae0700d0a14e0702291433383381c089448c8e04e070225123137e381c0b45a221103047bb81c0b45a221102f477b81c0d7690b8dc6e0690b89b62d172b81c02d275b81c02d278381c02d27ab81c02d27d381c02d27f381c02d281381c02e283381c02f284b81c02f286381c030288381c031289b81c03328ab81c03428bb81c03628cb81c03728db81c03928e381c03b28eb81c03d28f381c03f28fb81c041290381c044290381c046290381c049290381c04c28fb81c04e28f381c05228e381c05528d381c05828bb81c05c28ab81c060289b81c064288b81c068287381c06c286381c070285381c075284381c079283381c07e282381c083281381c088280381c08d27f381c09227e381c09827d381c09d27cb81c0a327bb81c0a927ab81c0b0279b81c0b6278381c0be276381c0c7272b81c0d5200000000000000000000000000000065ac05a8ab16d2a45bea7171381c0a6271b81c0a6272b81c0a6273381c0a7273b81c0a8274381c0a9274381c0ab274b81c0ad274b81c0af274b81c0b2274b81c0b5274b81c0b9274381c0bd273b81c0c1272b81c0c7271b81c0cd270358401f4f017fb90602e0181b81c0dc282b81c0d9283381c0d6283b81c0d3283b81c0d0284381c0cd284b81c0ca284b81c0c7285381c0c4285381c0c1285381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨96,104,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13322 :=
  Segment.checked (readColumns 128 0x85381c0bc284b81c0ba284b81c0b8284381c0b6284381c0b4283b81c0b2283381c0b0282b81c0ae282b81c0ac282381c0aa281b81c0a9280b81c0a7280381c0a627f381c0a527eb81c0a427db81c0a327cb81c0a227bb81c0a127ab81c0a0279b81c0a0278b81c0a0277381c09f276381c09f274b81c0a0273b81c0a0272381c0a02702845bca116d2885aca3169294596a71612a84001dce0703709f6e070360a08e070354a18e07034ca24e070344a32e070340a3ce070338a46e070334a50e07032ca5ae070328a62e070328a6ae070324a72e070320a78e070320a80e070320a86e070320a8ce070320a92e070320a96e070324a9ce070324aa0e070328aa4e07032caa8e070330aace070334aaee070338ab2e07033cab4e070344ab4e070348ab6e070350ab6e070358ab6e07035cab6e070364ab6e07036cab4e070374ab4e01acb8c6aee81ab3b06a8f11a93d86a0fc1a6c08693081a244067d19100000074b81c0d9279b81c0d027cb81c0cc27f381c0c9281b81c0c6283b81c0c4285b81c0c3287b81c0c1289b81c0bf28bb81c0be28db81c0bc28fb81c0bb292381c0b9294381c0b8296b81c0b6299381c0b429bb81c0b329e381c0b12a1381c0b02a3b81c0ae2a6381c0ac2a8b81c0ab2ab381c0a92adb81c0a72afb81c0a52b1b81c0a42b3b81c0a32b5381c0a22b6b81c0a12b8b81c0a02ba381c0a02bb381c0a02bcb81c0a02be381c0a02bf381c0a12c0b81c0a12c1b81c0a22c2b81c0a32c3b81c0a52c4b81c0a72c5b81c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 12812 :=
  Segment.checked (readColumns 128 0x8ab81c033289381c032287b81c030285b81c088440bce0ee07021d0e2e381381c087438b4dfae0702cd6686430b11eee0702cd6686430ad1e0e07035da42a371b81a42a26d0a45cae0700a49d6e0700a49e0e0700a49eae0700a49f4e0700a89fce0700a8a04e0700aca0ce0700aca12e0700b0a18e0700b4a1ce0700bca22e0700c0a26e0700c4a28e0700cca2ce0700d4a2ee0700dca30e0700e4a32e0700eca34e0700f4a34e0700fca34e070108a34e070110a34e07011ca32e070128a30e070134a2ee070140a2ae070150a26e07015ca24e07016ca20e07017ca1ce07018ca18e07019ca16e0701aca12e0701c0a0ee0701d0a0ce0701e4a08e0701f8a06e07020ca02e070220a00e0702349fce0702489fae0702609f8e0702749f4e07028c9f2e0702a49eee0702c09eae0702d89e4e0702f89dce07031c9cce07035080000000000000000000000000017eb11662a45a8a516d2885bea1171381c0a0272381c09f273381c09f273b81c0a0274b81c0a1275381c0a2275b81c0a3276381c0a5276381c0a7276b81c0a9276b81c0ac276381c0af276381c0b2275b81c0b6275381c0bb274381c0c0273381c0c5272381c0cc27035841faf91813ac608e2182b81c0de283b81c0db284381c0d8284381c0d4284b81c0d1284b81c0ce285381c0cc285381c0c9285381c0c6285381c0c4285381c0c1285381c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨96,100,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 14165 :=
  Segment.checked (readColumns 128 0x84381c0be283b81c0bb283b81c0b9283381c0b7283381c0b5282b81c0b3282381c0b1282381c0af281b81c0ad281381c0ac280b81c0aa280381c0a827f381c0a727eb81c0a627e381c0a427d381c0a327cb81c0a227bb81c0a127ab81c0a027a381c09f279381c09e278381c09e277381c09d276381c09d274b81c09d273b81c09c272381c09c271381c09d26fa745b89d16c2785a89e167a7c592a0160a84570a317ab81c0d827fb81c0d5284381c0d2287b81c0cf28b381c0cd28e381c0cb290b81c0c9293b81c0c7295b81c0c6298381c0c529a381c0c429c381c0c329e381c0c229fb81c0c12a1b81c0c12a3381c0c12a4b81c0c12a6381c0c22a7381c0c22a8b81c0c32a9b81c0c32aab81c0c42abb81c0c52acb81c0c62ad381c0c82ae381c0c92aeb81c0cb2af381c0cd2af381c0ce2afb81c0d02afb81c0d22afb81c0d42afb81c0d62afb81c0d92af381c0db2af381c0de2aeb806b8e41ad3a46b2ed1abbc86aaf71a93f469f021a5c2468f101a0c6466d26100077381c0d227b381c0cb27e381c0c7280381c0c4282381c0c2284381c0c0286381c0be288381c0bd289b81c0bb28bb81c0ba28db81c0b928fb81c0b8291b81c0b6294381c0b5296381c0b4298b81c0b329b381c0b229e381c0b12a1381c0af2a3b81c0ae2a6381c0ad2a8b81c0ab2ab381c0aa2adb81c0a82afb81c0a72b1b81c0a52b3b81c0a42b5381c0a32b6b81c0a22b8381c0a22b9b81c0a12bb381c0a12bcb81c0a12be381c0a12bf381c0a12c0b81c0a12c1b81c0a22c2b81c0a32c3b81c0a52c4b81c0a62c5b81c0a82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 12943 :=
  Segment.checked (readColumns 128 0x22ae0700cca24e0700c8a1ee0700c4a18e070221102f383b81c087438b8e06e07021d0e2d37f381c0b359a190c2c47c381c0b359a190c2b478381c0d56ab2994b359a190c2b672381ac2a271381c02a274381c029277381c029279b81c02927c381c02927eb81c02a280b81c02a282b81c02b284381c02b286381c02c287b81c02d289381c02e28ab81c03028bb81c03128cb81c03228db81c03428eb81c03628f381c03828fb81c03a290381c03c290381c03e290b81c041290b81c043290381c046290381c04928fb81c04c28f381c04f28e381c05228d381c05628c381c05928b381c05d28a381c061289381c065288381c069287381c06e286381c072285381c077284b81c07c283b81c080282b81c086281b81c08b280b81c090280381c09627f381c09b27e381c0a127db81c0a727cb81c0ae27b381c0b527a381c0bd278381c0c6274381c0d4200000000000000000000000000000652b05a4a816c2945bca317028c5c6e0702889cae0702889cce07028c9cee0702909d2e0702949d2e07029c9d4e0702a09d6e0702ac9d6e0702b49d6e0702c09d6e0702cc9d4e0702dc9d2e0702ec9d0e0703009cee0703149cae0703309c4e07035481feed180b94604e0182381c0dd282b81c0da282b81c0d8283381c0d5283b81c0d2283b81c0cf283b81c0cd284381c0ca284381c0c7284381c0c5284381c0c2284381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨100,104,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 14181 :=
  Segment.checked (readColumns 128 0x83b81c0be283b81c0bc283381c0ba283381c0b8282b81c0b6282b81c0b4282381c0b2281b81c0b0281381c0ae281381c0ac280b81c0aa280381c0a927f381c0a727eb81c0a627e381c0a527d381c0a327cb81c0a227bb81c0a127b381c0a027a381c09f279381c09e278381c09e277381c09d276381c09c275381c09c274381c09c272b81c09c271b81c09c2702705ba9c16d2745ac9d168a785989f16228057aa1177b81c0da27e381c0d6282b81c0d3286b81c0d028a381c0ce28d381c0cc290381c0ca292b81c0c8295381c0c6297381c0c5299b81c0c429bb81c0c329db81c0c229f381c0c12a1381c0c12a2b81c0c12a4381c0c12a5b81c0c12a7381c0c12a8381c0c22a9b81c0c22aab81c0c32abb81c0c42acb81c0c52adb81c0c62ae381c0c82aeb81c0c92af381c0cb2afb81c0cd2b0381c0cf2b0381c0d12b0381c0d32b0381c0d52b0381c0d72b0381c0d92afb81c0dc2afb81c0de2af3846bae51adba86b2ee1ac3cc6aaf81a9bf86a1041a642868f121a0c6866b2910074b81c0d7279b81c0ce27cb81c0c827f381c0c5281381c0c2283381c0c0285381c0be286b81c0bd288b81c0bc28ab81c0ba28c381c0b928e381c0b8290381c0b7292381c0b6294b81c0b4297381c0b3299b81c0b229c381c0b129f381c0b02a2381c0af2a4b81c0ad2a7381c0ac2a9b81c0aa2ac381c0a92aeb81c0a82b0b81c0a62b2b81c0a52b4381c0a42b5b81c0a32b7b81c0a22b9381c0a22bab81c0a12bbb81c0a12bd381c0a12beb81c0a12bfb81c0a12c0b81c0a22c2381c0a32c3381c0a42c4381c0a52c5381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 12912 :=
  Segment.checked (readColumns 128 0x22ce0700d4a28e0700cca22e0700c8a1ae0702211030384b81c088440bce0ae07021d0e2e380381c087438b4df4e0702cd6686430b11e6e07032994b359a190c2b575381c0dd6a0acdb82a173381c02a276381c02a278b81c02a27b381c02a27d381c02a27fb81c02a281b81c02b283381c02b285381c02c286b81c02d288381c02e289b81c02f28b381c03028c381c03228d381c03328e381c03528eb81c03728fb81c03928fb81c03b290381c03d290b81c040290b81c042290b81c045290381c048290381c04b28fb81c04e28eb81c05128db81c05428cb81c05828bb81c05b28ab81c05f289b81c063288b81c067287b81c06c286b81c070285b81c075284b81c079284381c07e283381c083282381c088281381c08e280381c09327fb81c09927eb81c09f27db81c0a527cb81c0ab27bb81c0b227ab81c0b9278b81c0c2276381c0cd200000000000000000000000000000065ab85a6a916ca985bea51702905c6e0702909cae0702909cce0702949cee0702989d0e07029c9d2e0702a49d4e0702ac9d4e0702b49d6e0702c09d6e0702cc9d4e0702d89d4e0702e89d2e0702f89cee07030c9cce0703289c6e07034481faf117fb9c602e2181381c0de281b81c0db282381c0d9282b81c0d6283381c0d3283381c0d0283b81c0cd283b81c0cb283b81c0c8283b81c0c6283b81c0c3283b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨104,112,224,240,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13597 :=
  Segment.checked (readColumns 128 0x87381c0ba286b81c0b8286b81c0b6286381c0b4286381c0b1285b81c0af285b81c0ad285381c0ab284b81c0a9284381c0a7283b81c0a6283381c0a4282b81c0a3281b81c0a1281381c0a0280381c09f27fb81c09e27eb81c09d27db81c09c27cb81c09b27bb81c09a27ab81c09a279381c09a277b81c09a276b81c09a275381c09a273b81c09a272b81c09a271381c09b26fa6c5b69c16b2745a29e16527c582a115c29041e2e07036c9fae070360a0ae070354a1ae07034ca26e070344a32e07033ca3ee070334a48e07032ca50e070328a5ae070324a62e070320a6ae07031ca72e070318a78e070318a80e070318a86e070318a8ce070318a90e070318a96e070318a9ae07031caa0e070320aa4e070324aa8e070324aace07032caaee070330ab2e070334ab2e07033cab4e070340ab6e070348ab6e070350ab6e070358ab6e07035cab6e070364ab4e07036cab4e070378ab2e01ac3906aee81aabb46a6f21a8bdc69cfd1a5c0c68f091a14446771b10000075b81c0d7279b81c0d027cb81c0cc27eb81c0c9281381c0c7282b81c0c5284b81c0c4286b81c0c2288b81c0c128ab81c0bf28c381c0be28e381c0bc290b81c0bb292b81c0b9295381c0b7297b81c0b629a381c0b429cb81c0b229fb81c0b12a2381c0af2a4b81c0ad2a7381c0ab2a9b81c0a92ac381c0a72ae381c0a52b0381c0a32b2381c0a22b3b81c0a12b5381c0a02b6b81c0a02b8381c09f2b9b81c09f2bb381c09f2bcb81c09f2bdb81c0a02bf381c0a12c0381c0a22c1381c0a32c2381c0a52c3381c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 12791 :=
  Segment.checked (readColumns 128 0x8bb81c03828ab81c037288b81c035287381c034285381c089448c8e0ce0702251231380b81c088440c0df8e0702d16888440bd1ece07032994b45a21d0e2e577381c0da680b8da62d16f0b45cce0700b09d8e0700b09e2e0700b09ece0700b49f4e0700b49fee0700b4a06e0700b8a0ce0700bca14e0700c0a1ae0700c4a20e0700c8a24e0700cca28e0700d4a2ce0700d8a30e0700e0a32e0700e8a34e0700f0a36e0700f8a38e070100a3ae070108a3ae070114a3ae07011ca3ae070128a38e070134a36e070140a34e07014ca30e070158a2ce070168a28e070174a22e070184a1ee070194a1ae0701a4a16e0701b8a12e0701c8a0ee0701d8a0ae0701eca06e070200a04e070214a00e0702289fce07023c9fae0702509f6e0702689f4e07027c9f0e0702949ece0702ac9eae0702c89e6e0702e09e0e0703009d8e0703289c4e0703688000000000000000000000000000188b4167ab05aea816ea985c0a5171b81c0a4272b81c0a4273b81c0a4274381c0a4274b81c0a5275381c0a7275b81c0a8276381c0aa276381c0ac276381c0af276381c0b2276381c0b5275b81c0b9274b81c0bd274381c0c2273381c0c7271b81c0ce270364604f8182bbc60ce4184381c0de284b81c0db285381c0d8285b81c0d4286381c0d1286381c0ce286b81c0cb286b81c0c8286b81c0c5287381c0c2287381c0c0287381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨104,112,240,256,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13800 :=
  Segment.checked (readColumns 128 0x210e0702f8a10e0702f0a10e0702e4a10e0702dca10e0702d4a0ee0702c8a0ee0702c0a0ce0702b8a0ce0702b0a0ae0702a8a08e0702a0a06e070298a04e070294a02e07028ca00e0702889fce0702849fae07027c9f6e0702789f4e0702749f0e0702709ece07026c9e8e07026c9e4e0702689e0e0702649dae0702649d6e0702649d0e0702649cce0702649c6e0702649c09916e2685b09a169a6c5989c1622745789e159a845e2e07036c9fae070360a0ce070354a1ae070348a28e070340a34e070338a3ee07032ca4ae070328a52e070320a5ce070318a64e070314a6ce070310a74e07030ca7ce070308a82e070308a88e070304a8ee070304a94e070304a9ae070308a9ee070308aa4e07030caa8e07030caace070310ab0e070314ab4e07031cab6e070320ab8e070328abae070330abce070334abce07033cabee070344abee07034cabee070354abee07035cabce070364abce070370abae070378ab8e11adb946b2ea1abbbc6aaf31a9be46a0ff1a6c146930b1a244c67d1d100075381c0d5279381c0ce27bb81c0ca27e381c0c7280381c0c5281b81c0c3283b81c0c1285381c0c0286b81c0bf288b81c0be28a381c0bc28c381c0bb28e381c0ba290381c0b9292381c0b8294b81c0b7297381c0b5299b81c0b429cb81c0b329f381c0b22a2381c0b02a5381c0af2a7b81c0ad2aa381c0ac2acb81c0aa2aeb81c0a92b0b81c0a82b2b81c0a72b4381c0a62b5b81c0a52b7381c0a42b8b81c0a42ba381c0a42bb381c0a42bcb81c0a42be381c0a42bf381c0a52c0381c0a62c1381c0a72c2381c0a92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 12417 :=
  Segment.checked (readColumns 128 0x8ab81c03a289b81c038288381c037286b81c035284b81c08a450d0e0ae0702291433380b81c089448c4df6e0702d16888440c11eae07032994b45a221102f577381c0db680bcda62e16f0b85cae0700b49d6e0700b49e0e0700b49eae0700b49f4e0700b89fce0700b8a04e0700b8a0ae0700bca12e0700c0a18e0700c4a1ee0700c8a24e0700cca2ae0700d0a2ee0700d8a32e0700e0a36e0700e4a38e0700eca3ce0700f4a3ee0700fca3ee070108a40e070110a40e07011ca40e070124a40e070130a3ee07013ca3ce070148a38e070154a34e070164a30e070170a2ae070180a26e070190a22e0701a0a1ce0701b0a18e0701c4a14e0701d4a10e0701e8a0ce0701f8a08e07020ca04e070220a00e0702349fce07024c9f8e0702609f4e0702789f0e0702909ece0702a89e8e0702c49e4e0702e09dee0703009d6e0703249c4e070368800000000000000000000000000000019ab216aab85b6ab1702a85c4e0702a49c6e0702a49cae0702a89cce0702a89cee0702b09cee0702b49d0e0702bc9d0e0702c49d0e0702d09d0e0702dc9d0e0702ec9cee0702f89cce07030c9cae0703209c6e07033c9c0d91007cbb05fce2180381c0de281381c0db281b81c0d8282381c0d5282b81c0d2283381c0cf283b81c0cc283b81c0c9284381c0c6284381c0c3284381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨104,112,224,240,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13376 :=
  Segment.checked (readColumns 128 0x84b81c0bd284381c0bb284381c0b9284381c0b7283b81c0b5283381c0b3283381c0b1282b81c0af282381c0ad281b81c0ab281b81c0a9280b81c0a8280381c0a627fb81c0a527eb81c0a427db81c0a327d381c0a227c381c0a127b381c0a027a381c09f279381c09f278381c09e277381c09e275b81c09e274381c09e273381c09e271b81c09f27027c5baa016ca845aaa216828c594a5160aa04001e4e07036c9fae07035ca0ce070354a1ce07034ca28e070344a34e07033ca40e070334a4ae070330a54e07032ca5ce070328a66e070324a6ee070320a74e07031ca7ce07031ca82e07031ca8ae07031ca90e07031ca94e07031ca9ae070320a9ee070320aa4e070324aa8e070328aace07032cab0e070330ab2e070334ab6e070338ab8e070340ab8e070344abae07034cabae070354abce070358abce070360abae070368abae070370ab8e070378ab6e11ad3946b2ea1abbb86acf31a9be06a2fe1a74106950b1a2c4867d1c10000076381c0d627a381c0cf27d381c0cb27f381c0c8281b81c0c6283b81c0c4285b81c0c2287381c0c0289381c0bf28b381c0bd28d381c0bc28f381c0ba291381c0b9293b81c0b7296381c0b6298b81c0b429b381c0b329db81c0b12a0381c0af2a3381c0ae2a5b81c0ac2a8381c0ab2aab81c0a92ad381c0a72af381c0a52b1b81c0a42b3381c0a32b5381c0a22b6b81c0a12b8381c0a12b9b81c0a02bb381c0a02bcb81c0a02bdb81c0a02bf381c0a12c0381c0a12c1b81c0a22c2b81c0a42c3b81c0a52c4b81c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12789 :=
  Segment.checked (readColumns 128 0x22ee0700d4a28e0700d0a22e0700c8a1ce0702251231385381c088440bce0ce07021d0e2e381381c087438b4df8e0702cd6686430b11ece07032994b359a190c2b577381c0da678acda62a16e8a85cae0700a89d6e0700a49e0e0700a89eae0700a89f4e0700a89fce0700a8a04e0700aca0ae0700b0a12e0700b4a18e0700b8a1ee0700bca22e0700c0a26e0700c8a2ae0700cca2ce0700d4a30e0700dca32e0700e4a32e0700eca34e0700f4a34e070100a34e070108a34e070114a34e07011ca32e070128a32e070134a2ee070140a2ae070150a28e07015ca24e07016ca20e07017ca1ce07018ca18e07019ca14e0701aca12e0701c0a0ee0701d0a0ae0701e4a08e0701f8a04e07020ca02e0702209fee0702349fce07024c9f8e0702609f6e0702789f4e0702909f0e0702a89ece0702c09e8e0702dc9e2e0702fc9dae0703249c6e0703648000000000000000000000000000182b41672ac5aaa716da945c0a4171381c0a3272381c0a3273381c0a3274381c0a3274b81c0a4275381c0a6275b81c0a7275b81c0a9276381c0ab276381c0ae276381c0b1275b81c0b4275381c0b8274b81c0bc273b81c0c1272b81c0c7271b81c0ce27036041faf6180ba0606e0182381c0dd282b81c0da283381c0d6283b81c0d3284381c0d0284381c0cd284b81c0cb284b81c0c8284b81c0c5284b81c0c2284b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)

def b16 : Box := ⟨104,108,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c0 : Segment b16 0 128 14187 :=
  Segment.checked (readColumns 128 0x83381c0bf283381c0bd283381c0bb282b81c0b8282b81c0b6282381c0b4282381c0b2281b81c0b0281381c0ae280b81c0ad280b81c0ab27fb81c0a927f381c0a827eb81c0a627e381c0a527d381c0a427cb81c0a227c381c0a127b381c0a027a381c09f279381c09e278b81c09e277b81c09d276b81c09c275b81c09c274381c09b273381c09b271b81c09b27026c5bc9c16da705ae9c169a7459c9e163a7c57ea0173381c0de5aa8cdeee07035ca04e070350a14e070344a22e07033ca30e070330a3ce070328a46e070320a50e07031ca5ae070314a62e070310a6ce07030ca74e070308a7ae070304a82e070300a88e070300a8ee070300a94e070300a9ae070300aa0e070304aa4e070304aaae070308aaee07030cab2e070310ab6e070314ab8e07031cabce070320abee070328ac0e07032cac0e070334ac2e07033cac2e070344ac2e07034cac2e070354ac2e07035cac2e070368ac0e070370ac0e01afb886bae61ae3ac6b4f01ac3d06acfa1a9bfc6a1051a6430691131a0c706692c10078381c0d027bb81c0ca27e381c0c6280381c0c3282381c0c1284381c0bf285b81c0bd287b81c0bc289381c0bb28b381c0b928d381c0b828eb81c0b7290b81c0b6293381c0b5295381c0b4297b81c0b329a381c0b129d381c0b02a0381c0af2a3381c0ae2a5b81c0ac2a8381c0ab2aab81c0aa2ad381c0a82af381c0a72b1381c0a52b3381c0a42b4b81c0a32b6b81c0a32b8381c0a22b9b81c0a12bb381c0a12bc381c0a12bdb81c0a12bf381c0a12c0381c0a22c1381c0a22c2381c0a32c3381c0a52c4381c0a72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b16c128 : Segment b16 128 256 12901 :=
  Segment.checked (readColumns 128 0x22ee0700d8a2ae0700d0a24e0700cca1ee0700c4a16e0702211030383b81c088440bce04e07021d0e2e37eb81c0b45a21d0e2d47b381c0ca652cd6686430b15dce070361a82b36b8ac5c6e0700a89d2e0700a89dee0700a89e8e0700a89f0e0700a89f8e0700a8a02e0700aca08e0700aca10e0700b0a16e0700b4a1ee0700b8a24e0700bca2ae0700c0a2ee0700c4a32e0700cca36e0700d4a3ae0700d8a3ce0700e0a3ee0700e8a40e0700f0a40e0700fca42e070104a42e070110a42e070118a40e070124a3ee070130a3ce07013ca38e07014ca34e070158a30e070168a2ce070178a28e070184a24e070198a20e0701a8a1ce0701b8a18e0701cca14e0701dca10e0701f0a0ce070204a0ae070218a06e07022ca02e0702449fee0702589fce0702709f8e0702889f4e0702a09f0e0702bc9ece0702d89e6e0702f89dce0703209c8e070364800000000000000000000000000000196af16a2a85b4a816fa985c4e0702989c6e0702989cae0702989cce0702989cee0702a09d0e0702a49d2e0702ac9d4e0702b49d4e0702bc9d4e0702c89d4e0702d49d4e0702e49d2e0702f49d0e0703089cce07031c9c8e0703389c4e07036081faea18038c602e0181381c0dc281b81c0da282381c0d7282b81c0d4282b81c0d1283381c0ce283381c0cc283381c0c9283381c0c6283381c0c4283b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b16_ok : Covered b16 := finish (Segment.join b16c0 b16c128 (by decide) (by decide)) (by decide)

def b17 : Box := ⟨108,112,240,256,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c0 : Segment b17 0 128 14195 :=
  Segment.checked (readColumns 128 0x83381c0c0282b81c0be282b81c0bb282b81c0b9282381c0b7282381c0b5281b81c0b3281381c0b1281381c0af280b81c0ad280381c0ab27fb81c0aa27f381c0a827eb81c0a727e381c0a527d381c0a427cb81c0a327c381c0a127b381c0a027a381c09f279b81c09e278b81c09e277b81c09d276b81c09c275b81c09b274b81c09b273b81c09b272381c09b271381c09b26fa6c5b89b16ca705aa9c1682745949d161278576a0179381c0d927f381c0d5283b81c0d2287b81c0cf28ab81c0cd28db81c0cb290b81c0c9293381c0c7295b81c0c5298381c0c429a381c0c329c381c0c229e381c0c12a0381c0c02a1b81c0c02a3b81c0c02a5381c0c02a6b81c0c02a7b81c0c02a9381c0c12aa381c0c12abb81c0c22acb81c0c32adb81c0c42ae381c0c52af381c0c72afb81c0c82b0381c0ca2b0b81c0cc2b1381c0ce2b1381c0cf2b1381c0d12b1b81c0d42b1b81c0d62b1381c0d82b1381c0da2b0b81c0dd2b03806bee31af3a06baec1adbc46b2f61ab3ec6a9001a841869b0d1a44506831e10076381c0d427a381c0cc27cb81c0c727f381c0c4281381c0c2283381c0bf284b81c0be286b81c0bc288381c0bb28a381c0ba28bb81c0b928db81c0b728fb81c0b6291b81c0b5293b81c0b4296381c0b3298b81c0b229b381c0b129e381c0af2a1381c0ae2a4381c0ad2a6b81c0ac2a9381c0aa2abb81c0a92ae381c0a72b0381c0a62b2381c0a52b3b81c0a42b5b81c0a32b7381c0a22b8b81c0a22ba381c0a12bbb81c0a12bcb81c0a12be381c0a12bf381c0a12c0b81c0a22c1b81c0a32c2b81c0a42c3b81c0a62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b17c128 : Segment b17 128 256 12897 :=
  Segment.checked (readColumns 128 0x8c381c03728b381c035289b81c034288381c032286381c089448c4e10e0702211030382381c087438b8dfee0702d16887438b51f2e0702d16887438b51e4e070355aaca652cd6686430b19cee070379a62b36f8ac5cce0700a89d8e0700a89e2e0700a89ece0700a89f4e0700a89fce0700aca04e0700aca0ce0700b0a14e0700b4a1ae0700b4a20e0700b8a26e0700c0a2ce0700c4a32e0700c8a34e0700d0a38e0700d8a3ae0700dca3ee0700e4a40e0700f0a40e0700f8a42e070100a42e07010ca42e070114a42e070120a40e07012ca3ee070138a3ae070144a36e070154a32e070160a2ee070170a2ae070180a26e070190a22e0701a0a1ee0701b0a1ae0701c0a16e0701d4a12e0701e8a0ee0701fca0ae070210a08e070224a04e070238a00e0702509fce0702649f8e07027c9f6e0702949f2e0702b09eee0702cc9e8e0702ec9e0e0703109d4e0703408000000000000000000000000000000198b016a2b05b6a91702a05c4e07029c9c8e07029c9cae0702a09cce0702a09cee0702a49d0e0702ac9d2e0702b49d2e0702bc9d4e0702c89d4e0702d49d2e0702e09d2e0702f09d0e0703009cee0703149cae07032c9c6e07035081f6ef17f394600e0180b81c0dd281381c0db281b81c0d8282381c0d5282381c0d2282b81c0cf282b81c0cd282b81c0ca283381c0c7283381c0c5283381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b17_ok : Covered b17 := finish (Segment.join b17c0 b17c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨96,112,224,256,77824,98304⟩ := (cutF 88064 (cutA 104 (cutB 240 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutB 240 (cutF 82944 b4_ok b5_ok) (cutF 82944 b6_ok b7_ok))) (cutA 104 (cutF 93184 (cutB 240 b8_ok b9_ok) (cutB 240 b10_ok (cutA 100 b11_ok b12_ok))) (cutF 93184 (cutB 240 b13_ok b14_ok) (cutB 240 b15_ok (cutA 108 b16_ok b17_ok)))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
