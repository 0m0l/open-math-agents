import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
def b0 : Box := ⟨144,152,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14105 :=
  Segment.checked (readColumns 128 0x232e0702e8a30e0702dca30e0702d0a30e0702c4a2ee0702bca2ee0702b0a2ce0702a8a2ce0702a0a2ae070294a28e07028ca28e070284a26e07027ca24e070274a22e07026ca20e070264a1ce070260a1ae070258a16e070254a12e070250a0ee07024ca0ce070248a08e070244a04e0702409fee07023c9fae0702389f4e0702389f0e0702389eae0702389e4e0702389dee0702389d8e0702389d2e0702389cce07023c9c6e07023c9c09016e2405ae911682485909316025457097178b81c0dc55278df8e070360a08e070354a16e07034ca24e070340a2ee070338a3ae070330a44e07032ca4ce070324a56e070320a5ee07031ca66e070318a6ce070318a74e070314a7ae070314a80e070314a86e070314a8ce070318a92e070318a96e07031ca9ae070320a9ee070324aa2e070328aa6e07032caaae070330aace070338aaee07033cab0e070344ab0e070348ab2e070350ab2e070358ab2e07035cab2e070364ab0e07036cab0e070370aaee070378aace01aab906a6e91a93b869ef31a6be0694fe1a34106850c5023ca79155222ca5f255321c94e85153a0c54e811522005d4e0703653e80378b81c0d44ca04dece070345248337d381c0ce27f381c0cc281381c0cb283381c0c9284b81c0c7286b81c0c5288b81c0c428ab81c0c228cb81c0bf28eb81c0bd290b81c0bb292b81c0b8295381c0b5297b81c0b229a381c0af29d381c0ab29fb81c0a72a2381c0a32a4381c09f2a6b81c09b2a9381c0972ab381c0932ad381c0922aeb81c0912b0b81c0912b2381c0912b3b81c0922b5381c0922b6381c0932b7b81c0942b9381c0952ba381c0972bbb81c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 13251 :=
  Segment.checked (readColumns 128 0x93381c047291b81c045290b81c04328f381c04128db81c04028c381c03e28a381c03c288b81c08e470ece1ae0702351a3a384381c08c460e0e06e070231183737f381c0b65b22d163647bb81c0cb65ad96c8b458d95dee07036d9a353688d05b834172381c034275381c034277b81c03427a381c03427cb81c03427eb81c034280b81c035282b81c036284381c037285b81c038287381c039288381c03a289b81c03b28ab81c03d28bb81c03f28c381c04028d381c04228db81c04428e381c04628eb81c04928eb81c04b28eb81c04d28eb81c05028eb81c05328e381c05528db81c05928c381c05c28b381c05f28a381c063288b81c066287b81c06a286381c06e285381c072283b81c077282b81c07b281b81c07f280b81c08427fb81c08927eb81c08e27db81c09327cb81c09827c381c09d27b381c0a327ab81c0a8279b81c0ae278b81c0b4278381c0bb276b81c0c2275381c0cb271381c0da200000000000000000000000000000682d85b2b11702b85c6e0702b09cae0702ac9d0e0702a89d4e0702a89d8e0702a89dce0702ac9e0e0702b09e2e0702b49e4e0702bc9e6e0702c49e8e0702cc9e8e0702d89e8e0702e49e6e0702f09e2e0703009dae0703109d2e070328a1afa72381c0d0388bd1c0d9289bac628e018ab81c0db28ab81c0d628b381c0d228bb81c0ce28bb81c0ca28c381c0c628c381c0c328c381c0c028cb81c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨144,152,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13997 :=
  Segment.checked (readColumns 128 0x8ab81c0bb28ab81c0b828a381c0b628a381c0b328a381c0b1289b81c0ae289381c0ac289381c0aa288b81c0a7288381c0a5288381c0a3287b81c0a1287381c09f286b81c09e286381c09c285381c09a284b81c099283b81c098282b81c097282381c096281381c094280381c09427f381c09327db81c09227cb81c09227b381c09127a381c091278b81c091277381c091275b81c091274b81c092273381c092271b81c09327024c5b89416ba545a496165a605849915da6c5629f178b81c0db27e381c0d8282b81c0d5286381c0d2289b81c0d028cb81c0cf28f381c0cd291b81c0cb294381c0ca296381c0c9298381c0c829a381c0c829c381c0c729e381c0c729fb81c0c72a1381c0c72a2b81c0c72a4381c0c72a5b81c0c82a6b81c0c82a8381c0c92a9381c0ca2aa381c0cb2ab381c0cc2abb81c0cd2acb81c0cf2ad381c0d02adb81c0d22adb81c0d32ae381c0d52ae381c0d62ae381c0d82ae381c0d92adb81c0db2adb81c0dd2ad3806b2e11ac3986acea1aabbc6a6f41a83e469cff4da48a950550a2ca8d0c52220a811552a14a6f215320894e801531fc54c7d1519f05d4e0703613c7d379381c0d34b9f8deee070341208037db81c0cd280381c0cb281b81c0c9283b81c0c7285b81c0c6287381c0c4289381c0c228b381c0c028d381c0be28f381c0bc291381c0b9293381c0b7295b81c0b4298381c0b129b381c0ae29db81c0ab2a0381c0a82a2b81c0a52a5381c0a12a7b81c09e2aa381c09a2ac381c0972ae381c0952afb81c0942b1b81c0932b3381c0932b4b81c0932b6381c0942b7b81c0942b9381c0952ba381c0962bbb81c0972bcb81c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 13267 :=
  Segment.checked (readColumns 128 0x92b81c045291b81c043290381c04128f381c03f28db81c03d28c381c03b28a381c03a288b81c08c460e0e1ae0702311837384381c08b458d8e06e0702d96c8b458d51fce0702d56a8a450d11eee070359accb65ad56a8a450cd9dee07036d98323688c45b631172381c031275381c031277b81c03127a381c03127c381c03127e381c032280381c032282381c033283b81c034285381c035286b81c036287b81c037288b81c039289b81c03a28ab81c03c28bb81c03e28c381c03f28cb81c04128d381c04428d381c04628db81c04828db81c04b28d381c04d28d381c05028cb81c05328bb81c05628ab81c059289b81c05d288b81c060287b81c064286381c068285381c06c284381c070283381c074282381c079281381c07d280381c08227fb81c08727eb81c08c27db81c09127d381c09627cb81c09c27bb81c0a127b381c0a727a381c0ad279b81c0b3278b81c0ba277b81c0c1275b81c0ca271381c0da200000000000000000000000000000662dc5acb116eab85c4e0702ac9c8e0702a89cee0702a89d2e0702a49d6e0702a89dae0702a89dee0702ac9e0e0702b49e2e0702b89e4e0702c09e6e0702c89e6e0702d49e4e0702e09e2e0702f09dee0702fc9d8e0703109d0e070324a0efe72381c0d0386bd5c0d92883b0622e1188b81c0db289381c0d7289b81c0d3289b81c0cf28a381c0cb28a381c0c828ab81c0c428ab81c0c128ab81c0be2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨144,152,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14020 :=
  Segment.checked (readColumns 128 0x228e0702f0a28e0702e4a28e0702d8a28e0702d0a26e0702c4a26e0702bca26e0702b0a24e0702a8a24e0702a0a22e070294a22e07028ca20e070284a1ee07027ca1ce070274a1ae07026ca18e070264a16e070260a12e070258a10e070254a0ce070250a08e07024ca06e070248a02e0702409fee07023c9fae07023c9f6e0702389f0e0702349ece0702349e6e0702349e0e0702349dae0702349d4e0702349cee0702349c8e0702349c08d16ea385b08e16923c5949016124457692178b81c0dc58258df8e070360a0ae070354a18e070348a24e070340a30e070334a3ce07032ca46e070324a4ee07031ca58e070314a60e070310a68e07030ca70e070308a76e070304a7ee070304a84e070304a8ae070304a90e070304a96e070304a9ae070308aa0e070308aa4e07030caa8e070310aace070314ab0e070318ab2e070320ab4e070328ab6e07032cab8e070334ab8e07033cabae070344abae070348abae070350abae070358abae070360ab8e070368ab6e070370ab4e070378ab2e11ac3946acea1aabb86a4f31a83e469aff1a541468b0c1a045066f1f10074b81c0d8278381c0d227ab81c0cf27cb81c0cd27e381c0cb280381c0c9281b81c0c8283381c0c6284b81c0c5286b81c0c3288381c0c228a381c0c028bb81c0be28db81c0bc28fb81c0ba292381c0b8294b81c0b6297381c0b3299b81c0b129cb81c0ae29f381c0ab2a2381c0a82a4b81c0a52a7381c0a22a9b81c09e2abb81c09c2ad381c09a2af381c0992b0b81c0992b2381c0982b3b81c0982b5381c0982b6b81c0992b7b81c09a2b9381c09a2ba381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 12928 :=
  Segment.checked (readColumns 128 0x91b81c049290b81c04728f381c04528e381c04328cb81c04128b381c040289b81c03e287b81c08e470f0e18e0702391c3b383b81c08d468e8e04e0702dd6e8d468e51fae0702d96c8c460e11ece070359accb65ad96c8c460dd9dce07036d9a363688d45b635172381c034275381c034277b81c03427a381c03427c381c03527e381c035280381c035282381c036284381c037285b81c037287b81c038288b81c03a28a381c03b28b381c03c28c381c03e28d381c04028e381c04228eb81c04428f381c046290381c048290381c04a290b81c04c290b81c04f290b81c052290b81c054290381c05828f381c05b28db81c05e28cb81c06228b381c065289b81c069288b81c06d287381c071285b81c075284381c079283381c07e281b81c082280b81c08727fb81c08c27eb81c09127db81c09627cb81c09c27bb81c0a127ab81c0a7279b81c0ad278b81c0b3277b81c0ba276b81c0c2274b81c0cb271381c0da20000000000000000000000000000000643045acb716ead05c0b1172381c0b0273381c0b0274381c0b0274b81c0b0275b81c0b1276381c0b2276b81c0b4277381c0b6277381c0b8277381c0bb276b81c0be276381c0c1275381c0c6273b81c0ca272381c0d12843d9c0da2863b061ae2187381c0dc287b81c0d8288381c0d4288b81c0d0289381c0cc289381c0c9289b81c0c5289b81c0c228a381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨144,152,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 13826 :=
  Segment.checked (readColumns 128 0x88381c0be288381c0bb288381c0b8288381c0b6287b81c0b3287b81c0b1287b81c0ae287381c0ac287381c0aa286b81c0a8286b81c0a6286381c0a4285b81c0a2285381c0a0284b81c09e284381c09c283b81c09b282b81c099282381c098281381c097280381c09627fb81c09527eb81c09427db81c09327cb81c09227bb81c09127a381c091279381c090277b81c090276381c090275381c090273b81c090272381c0912702445ba9216ca485a893166a5058a9515f25856a99178b81c0db27eb81c0d7282b81c0d5286b81c0d2289b81c0d028cb81c0cd28fb81c0cb292381c0ca294b81c0c8296b81c0c7299381c0c529b381c0c429d381c0c429eb81c0c32a0b81c0c32a2381c0c22a3b81c0c22a5381c0c32a6b81c0c32a7b81c0c32a9381c0c42aa381c0c52ab381c0c62ac381c0c72ad381c0c82adb81c0c92aeb81c0cb2af381c0cc2af381c0ce2afb81c0d02afb81c0d22b0381c0d32b0381c0d52b0381c0d72afb81c0d92afb81c0db2af381c0dd2aeb806b8e21adb986b2eb1ac3c06aaf51a9be86a1001a6c186930d1a24546791f10075381c0d7278b81c0d127b381c0ce27d381c0cb27eb81c0c9280b81c0c7282381c0c6283b81c0c4285b81c0c3287381c0c1288b81c0c028ab81c0be28cb81c0bc28e381c0bb290b81c0b9292b81c0b7295381c0b4297b81c0b229ab81c0b029d381c0ad2a0381c0ab2a2b81c0a82a5b81c0a62a8381c0a32aab81c0a02acb81c09e2aeb81c09c2b0381c09b2b1b81c09a2b3381c09a2b4b81c0992b6381c09a2b7b81c09a2b9381c09a2bab81c09b2bbb81c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12954 :=
  Segment.checked (readColumns 128 0x244e07011ca40e070110a3ce070108a38e070100a32e0700fca2ce0700f4a26e0702391c3b387b81c08d468e8e18e0702311838383b81c08c460dce06e0702d96c8b458d91fae0702d96c8b458d51eee0703419c34377381c0db660ccda23216d8c85c8e0700c89d2e0700c49dce0700c49e6e0700c49eee0700c89f8e0700c8a00e0700c8a06e0700cca0ee0700d0a14e0700d4a1ce0700d8a20e0700dca26e0700e0a2ae0700e8a2ee0700eca32e0700f4a34e0700fca36e070104a38e07010ca3ae070114a3ce07011ca3ce070128a3ce070130a3ce07013ca3ce070148a38e070154a34e070160a30e070170a2ce07017ca26e07018ca22e07019ca1ce0701aca18e0701bca12e0701cca0ee0701dca0ae0701f0a06e070200a02e0702149fee0702289fae07023c9f6e0702549f2e0702689f0e0702809ece0702949e8e0702b09e6e0702c89e2e0702e49dce0703049d4e0703289c4e070368800000000000000000000000000000001a6b716dacc5c0b1171b81c0b0272b81c0af273b81c0af274b81c0af275381c0b0275b81c0b2276381c0b3276b81c0b5276b81c0b7276b81c0ba276381c0bd275b81c0c1274b81c0c5273381c0ca271b81c0d02823e5c0d9284bb8614e4185b81c0dd286381c0d9286381c0d5286b81c0d1287381c0cd287b81c0ca287b81c0c7288381c0c4288381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨152,160,192,208,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14078 :=
  Segment.checked (readColumns 128 0x8bb81c0bc28bb81c0b928bb81c0b628bb81c0b328b381c0b128b381c0ae28b381c0ab28ab81c0a928ab81c0a728a381c0a4289b81c0a2289381c0a0289381c09e288b81c09c288381c09a287b81c098286b81c097286381c096285381c094284381c093283b81c092282b81c091281b81c090280b81c08f27fb81c08e27e381c08d27d381c08d27bb81c08d27a381c08c278b81c08c277b81c08c276381c08d274b81c08d273381c08d271b81c08e26fa385b68f16b24059e91163a4857e9315b2545e6e07036d529c37f381c0d7283381c0d4286b81c0d2289b81c0d028cb81c0ce28f381c0cc291b81c0ca294381c0c8296381c0c7298381c0c629a381c0c529c381c0c529db81c0c429fb81c0c42a1381c0c42a2b81c0c42a4381c0c42a5381c0c52a6b81c0c62a7b81c0c62a8b81c0c72a9b81c0c82aab81c0c92abb81c0cb2ac381c0cc2acb81c0ce2ad381c0cf2ad381c0d12adb81c0d32adb81c0d42adb81c0d62adb81c0d82adb81c0d92ad381c0db2ad381c0dd2acb806b0e21ab3986aaeb1a9bc06a2f51a73e8697001a3c1c6850e4ea40a791850a2c9468715221454883150a085d8e07035d3882379381c0d34aa10dece070341188937d381c0ce27f381c0cc281381c0ca282b81c0c9284b81c0c7286381c0c5288381c0c3289b81c0c128bb81c0bf28db81c0bd28fb81c0ba292381c0b8294381c0b5296b81c0b2299b81c0af29c381c0ab29eb81c0a72a1381c0a32a3b81c09f2a6381c09b2a8b81c0972aab81c0942acb81c0922ae381c0922b0381c0912b1b81c0922b3381c0922b4b81c0932b6381c0932b7381c0942b8b81c0962b9b81c0972) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 13210 :=
  Segment.checked (readColumns 128 0x24ee070128a4ae070120a46e070118a40e070110a3ae070108a34e070100a2ee0700fca28e0700f4a20e0702391c3c386381c08d468e8e0ee0702351a39381381c0b65b231183847e381c0cb65ad96c8c460dd5ece07034d9a36376b81c0dd668d4da43516f0d05cae0700d09d6e0700d09e0e0700d09e8e0700d09f2e0700d49fae0700d4a02e0700d4a0ae0700d8a10e0700dca16e0700e0a1ce0700e4a22e0700e8a26e0700f0a2ae0700f4a2ee0700fca32e070104a34e07010ca36e070114a38e07011ca3ae070124a3ce07012ca3ce070138a3ce070140a3ce07014ca3ae070158a36e070164a32e070170a2ee070180a28e07018ca24e07019ca1ee0701aca18e0701bca14e0701cca0ee0701dca0ae0701eca06e070200a02e0702109fee0702249fae0702389f6e07024c9f2e0702609eee0702789ece07028c9e8e0702a49e6e0702bc9e2e0702d49dee0702f09dae0703109d2e07033480000000000000000000000000000001a4b816d2cc5c0b0171b81c0ae273381c0ad274381c0ad275381c0ad276381c0ae277381c0ae278381c0b0278b81c0b1279381c0b3279b81c0b5279b81c0b8279b81c0ba279381c0be278381c0c2276381c0c6274381c0cb2863e1c8e070348e20f170374a24e9189b81c0de289b81c0d928a381c0d528ab81c0d028ab81c0cc28b381c0c928b381c0c528bb81c0c228bb81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨152,160,208,224,77824,82944⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14066 :=
  Segment.checked (readColumns 128 0x89381c0be289381c0bb289381c0b8289381c0b6289381c0b3289381c0b0289381c0ae288b81c0ac288b81c0a9288b81c0a7288381c0a5287b81c0a2287b81c0a0287381c09e286b81c09c286381c09a285b81c099285381c097284381c096283b81c094282b81c093281b81c092281381c091280381c09027f381c08f27e381c08e27d381c08d27bb81c08c27ab81c08c279381c08b277b81c08b276b81c08b275381c08b273b81c08c272381c08c2702305b88d16ba345a28e164a385828f15ca445e8e07036d5c9537f381c0d7283381c0d4287381c0d128a381c0cf28d381c0cc28fb81c0ca292381c0c8294b81c0c6296b81c0c4299381c0c329b381c0c229cb81c0c129eb81c0c02a0381c0c02a2381c0bf2a3b81c0bf2a4b81c0bf2a6381c0c02a7b81c0c02a8b81c0c12a9b81c0c22ab381c0c32abb81c0c42acb81c0c52adb81c0c62ae381c0c82aeb81c0ca2af381c0cc2af381c0ce2afb81c0cf2afb81c0d12afb81c0d32afb81c0d52afb81c0d72af381c0d92af381c0db2aeb81c0dd2ae3806b6e31acb9c6aeec1ab3c46a6f61a8bec69d011a542068d0f1a045c66f231075381c0d6278381c0d127ab81c0ce27cb81c0cc27e381c0ca27fb81c0c8281381c0c7282b81c0c6284381c0c4286381c0c3287b81c0c1289381c0c028b381c0be28cb81c0bc28eb81c0ba291381c0b8293381c0b6296381c0b3298b81c0b129bb81c0ae29eb81c0ab2a1381c0a82a4381c0a52a6b81c0a22a9381c09f2ab381c09c2acb81c09b2aeb81c09a2b0381c0992b1b81c0992b3381c0982b4b81c0992b6381c0992b7b81c09a2b8b81c09b2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12902 :=
  Segment.checked (readColumns 128 0x92381c04c291381c04a290381c04828f381c04628db81c04428c381c04228ab81c040289381c090480fce1ee07023d1e3d385b81c08e470f0e0ce0702351a3a380b81c0b75ba351a3947e381c0cb65ad96c8c460e15eae0703519837376381c0dd660dcda43616f0d45cae0700d49d4e0700d49dee0700d49e8e0700d49f0e0700d49f8e0700d4a00e0700d8a08e0700d8a10e0700dca16e0700e0a1ce0700e4a22e0700e8a28e0700eca2ce0700f4a32e0700f8a34e070100a38e070108a3ce070110a3ee070118a40e070120a42e070128a42e070134a44e07013ca44e070148a44e070154a40e070160a3ce07016ca38e070178a32e070188a2ee070198a28e0701a4a22e0701b4a1ce0701c4a16e0701d4a12e0701e8a0ce0701f8a06e07020ca02e0702209fee0702349f8e0702489f4e07025c9f0e0702709ece0702889eae0702a09e6e0702b89e2e0702d09dee0702ec9d8e07030c9d0e070334800000000000000000000000000000000194c316bae85beb6171381c0b4272381c0b3273381c0b3274381c0b3275381c0b4275b81c0b5276381c0b6276b81c0b8276b81c0ba276b81c0bc276b81c0c0275b81c0c3274b81c0c7273381c0cc271b81c0d22843cdc0dd285ba8618e0186b81c0db287381c0d6287b81c0d2287b81c0cf288381c0cb288b81c0c8288b81c0c4289381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨152,160,192,208,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 13969 :=
  Segment.checked (readColumns 128 0x228e0702f4a28e0702e8a26e0702dca26e0702d4a26e0702c8a24e0702c0a24e0702b4a22e0702aca22e0702a4a20e07029ca1ee070290a1ee070288a1ce070280a1ae07027ca18e070274a16e07026ca12e070264a10e070260a0ce07025ca08e070258a06e070254a02e07024c9fee07024c9fae0702489f6e0702449f0e0702409ece0702409e6e0702409e0e0702409dce0702409d6e0702409d0e0702409cae0702449c4e0702449be9216da4c5ac93168a5459296160a5c57499157a785e8e0703689fce07035ca0ee070350a1ce070348a28e070340a34e070338a40e070330a4ae07032ca52e070324a5ce070320a64e07031ca6ce070318a74e070318a7ae070318a82e070314a88e070314a8ee070318a94e070318a98e07031ca9ee07031caa2e070320aa8e070324aace070328aaee07032cab2e070330ab6e070334ab8e07033cab8e070340abae070348abce07034cabce070354abce07035cabce070360abce070368abae070370abae070378ab8e01adb8c6b2e71ac3b06acf11aa3d86a2fb1a740530922a5c1d3c8b2a343d42872a0c5d468529bc9146822522005467f1501f85d8e07035d367f379381c0d24a200deee07033d188437db81c0cc27fb81c0ca281b81c0c9283381c0c7285381c0c5286b81c0c3288b81c0c228ab81c0c028c381c0be28e381c0bb290381c0b9292b81c0b7294b81c0b4297381c0b129a381c0ae29cb81c0ab29f381c0a82a2381c0a52a4b81c0a12a7381c09e2a9b81c09a2abb81c0972adb81c0952afb81c0942b1381c0942b2b81c0932b4381c0942b5b81c0942b7381c0952b8b81c0952b9b81c0962bb381c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13238 :=
  Segment.checked (readColumns 128 0x24ee070120a4ae070114a44e07010ca40e070104a3ae0700fca34e0700f8a2ee0700f0a28e0702351a3a388381c08d468e4e18e0702311837383b81c08b458d8e04e0702d96c8b458d51fae07032d96b55aa29143457b381c0d4658ccddae07037598333690c85bc32172b81c031275381c031277b81c03127a381c03127c381c03227e381c032280381c033282381c033283b81c034285381c035286b81c036287b81c038289381c03928a381c03a28ab81c03c28bb81c03e28c381c04028cb81c04228d381c04428db81c04628db81c04928db81c04b28db81c04e28db81c05028d381c05328c381c05628b381c05a28a381c05d288b81c061287b81c064286b81c068285b81c06c284381c070283381c075282381c079281381c07e280381c08227fb81c08727eb81c08c27db81c09127d381c09727c381c09c27bb81c0a227ab81c0a827a381c0ae279381c0b4278381c0bb277381c0c3275381c0cd20000000000000000000000000000000672e85b0b316fac05c4e0702b89cae0702b49cee0702b49d2e0702b49d6e0702b49dae0702b89dee0702bc9e0e0702c49e2e0702c89e4e0702d09e4e0702dc9e4e0702e89e0e0702f49dce0703049d6e0703189cee07032ca0efb71b81c0d2386bcdc0dd287ba8620e0188381c0da288b81c0d5288b81c0d1289381c0cd289b81c0ca289b81c0c6289b81c0c328a381c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨152,160,208,224,82944,88064⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13875 :=
  Segment.checked (readColumns 128 0x87b81c0c0287b81c0bd287381c0ba287381c0b7287381c0b5287381c0b2287381c0b0286b81c0ae286b81c0ab286381c0a9286381c0a7285b81c0a5285b81c0a3285381c0a1284b81c09f284381c09d283b81c09b283381c09a282381c098281b81c097280b81c09627fb81c09527f381c09427e381c09327d381c09227c381c09127b381c090279b81c090278b81c08f277b81c08f276381c08f274b81c08f273381c08f271b81c08f2702405b89016c2445a6921662485889315e2545669717a381c0da27fb81c0d7283b81c0d4287b81c0d128ab81c0cf28db81c0cd290b81c0cb293381c0c9295381c0c7297b81c0c6299b81c0c429bb81c0c329db81c0c229fb81c0c22a1381c0c12a3381c0c12a4b81c0c12a6381c0c12a7381c0c22a8b81c0c22a9b81c0c32ab381c0c32ac381c0c42ad381c0c52ae381c0c62aeb81c0c82af381c0c92afb81c0cb2b0381c0cd2b0b81c0cf2b0b81c0d02b1381c0d22b1381c0d42b1381c0d62b0b81c0d82b0b81c0da2b0381c0dc2b0381c0de2afb806bae41ae3a46b4ed1acbc86acf71aa3f46a3031a7424693101a2460679221075b81c0d5278b81c0d027b381c0cd27d381c0ca27eb81c0c8280381c0c7282381c0c5283b81c0c4285381c0c2286b81c0c1288381c0bf28a381c0be28bb81c0bc28db81c0ba28fb81c0b8291b81c0b6293b81c0b4296b81c0b2299381c0af29c381c0ad29f381c0ab2a2381c0a82a4b81c0a62a7b81c0a32a9b81c0a02ac381c09e2adb81c09d2afb81c09b2b1381c09b2b2b81c09a2b4b81c09a2b6381c09a2b7381c09a2b8b81c09b2ba381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12925 :=
  Segment.checked (readColumns 128 0x246e070128a42e070120a3ee070114a3ae07010ca36e070104a30e0700fca2ae0700f8a24e0702391c3c387b81c08d468e8e16e0702351a39383381c0b65b2311838481381c0b65b22d163647e381c0cb65ad96c8b458d55eae0703559434376381c0dd660d0da43316e8cc5c8e0700c89d4e0700c89dee0700c89e6e0700c89eee0700c89f6e0700cc9fee0700cca06e0700d0a0ee0700d0a14e0700d4a1ae0700d8a20e0700dca26e0700e4a2ae0700e8a2ee0700f0a32e0700f4a34e0700fca38e070104a3ae07010ca3ce070114a3ce070120a3ee070128a3ee070134a3ee07013ca3ce070148a38e070154a36e070164a30e070170a2ce070180a28e07018ca22e07019ca1ee0701aca18e0701bca14e0701cca0ee0701e0a0ae0701f0a06e070204a02e0702189fee07022c9fae0702409f6e0702549f2e07026c9eee0702809ece0702989e8e0702b09e4e0702cc9e0e0702e89dae0703089d2e07033080000000000000000000000000000000001aaba16ead85c0b4171b81c0b3273381c0b2273b81c0b2274b81c0b3275381c0b4275b81c0b5276381c0b7276381c0b9276381c0bc276381c0bf275381c0c3274381c0c7273381c0cc271b81c0d2281bd9c0dd283bb0610e0184b81c0dc285381c0d7285b81c0d4286381c0d0286b81c0cc286b81c0c9287381c0c6287381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨144,152,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13862 :=
  Segment.checked (readColumns 128 0x222e0702f4a22e0702e8a20e0702e0a20e0702d4a20e0702cca1ee0702c0a1ce0702b8a1ce0702b0a1ae0702a8a18e0702a0a16e070298a16e070290a14e070288a12e070280a0ee07027ca0ce070274a08e070270a06e07026ca02e0702689fee0702649fae0702609f8e07025c9f4e0702589eee0702549eae0702549e4e0702549e0e0702549dae0702549d4e0702549cee0702589cae0702589c4e07025c9be9716da605ae9916926c5969c162278576a1157a9c41e2e07036c9fae07035ca0ce070350a1ae070348a28e070340a34e07033ca3ee070334a48e070330a52e07032ca5ce070328a64e070324a6ce070320a74e070320a7ce070320a82e070320a88e070320a8ee070320a94e070324a9ae070324a9ee070328aa4e070328aa8e07032caace070330ab0e070334ab4e070338ab6e070340ab8e070344abae070348abce070350abce070354abce07035cabee070360abce070368abce070370abce070374abae01ae3886b6e71ad3ac6b0f01ab3d46a8fa4f22caa2ff5121ca9d0652210a950d52a08a891553200a7b1f531f894c7c1531ec54a7a1511e45d6e070361387a379b81c0d24b1ecdf0e0703391e7e37e381c0cc280b81c0ca282381c0c8284381c0c6286381c0c4288381c0c2289b81c0c028bb81c0be28db81c0bc28fb81c0ba291b81c0b8294381c0b5296381c0b3298b81c0b029bb81c0ad29e381c0ab2a0b81c0a82a3b81c0a52a6381c0a22a8b81c09f2aab81c09c2ad381c0992af381c0972b1381c0962b2b81c0952b4381c0952b5b81c0952b7381c0952b8b81c0962ba381c0962bbb81c0972bcb81c0982be381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 13290 :=
  Segment.checked (readColumns 128 0x24ae070108a46e070100a40e0700f8a3ce0700f0a36e0700e8a30e0700e4a28e0702311837388b81c08b458d4e1ae0702291434384381c08a450cce06e0702d56a89448c91fce07032d96b55aa25123157bb81c0d1668c0ddee07036d962f3680bc5b42e172381c02e274b81c02e277381c02e279b81c02e27bb81c02e27db81c02f27fb81c02f281b81c030283381c031284b81c032286381c033287381c034288381c036289381c03728a381c03928ab81c03b28b381c03d28bb81c03f28c381c04128c381c04328c381c04528c381c04828c381c04b28bb81c04d28b381c05028ab81c054289b81c057288b81c05a287b81c05e286b81c062285b81c066284b81c06a283b81c06e282b81c072282381c077281381c07b280381c08027fb81c08527f381c08a27e381c08f27db81c09527d381c09a27c381c0a027bb81c0a527b381c0ac27a381c0b2279381c0b9278381c0c0276381c0ca271381c0da20000000000000000000000000000063ae85a6b116dab45c0ab171b81c0aa273381c0a9274381c0a9275381c0a9276381c0aa277381c0ab277b81c0ac278381c0ae278b81c0b0278b81c0b2279381c0b4278b81c0b7278381c0bb277381c0bf275b81c0c3274381c0c9272381c0cf2853ddc0d9286bb461ce3187381c0dc287b81c0d8287b81c0d4288381c0d0288381c0cc288b81c0c9288b81c0c6288b81c0c3288b81c0c02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨144,152,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13635 :=
  Segment.checked (readColumns 128 0x218e0702fca18e0702f4a18e0702e8a18e0702e0a16e0702d4a16e0702cca16e0702c4a14e0702b8a14e0702b0a12e0702a8a10e0702a0a10e070298a0ee070290a0ce070288a0ae070284a08e07027ca04e070278a02e0702709fee07026c9fce0702689f8e0702649f4e0702609f2e07025c9eee0702589eae0702549e6e0702549e0e0702509dce0702509d6e0702509d0e0702509cce0702509c6e0702549c09516e2585b29616a25c59c98163a6857e9b15ba78552a6179381c0db27eb81c0d7283381c0d4287381c0d228ab81c0d028db81c0ce290381c0cc292b81c0ca295381c0c9297b81c0c8299b81c0c629bb81c0c629db81c0c529fb81c0c42a1b81c0c42a3381c0c42a4b81c0c42a6381c0c42a7b81c0c42a9381c0c52aa381c0c62ab381c0c62ac381c0c72ad381c0c82ae381c0c92af381c0ca2afb81c0cc2b0381c0cd2b0b81c0cf2b0b81c0d12b1381c0d22b1381c0d42b1381c0d62b1381c0d82b1381c0d92b0b81c0db2b0b81c0dd2b03806bee31af3a06b8ec1ad3c46b0f61ab3ec6a7011a841c6990e1a3c546831f10075381c0d7279381c0d027bb81c0cd27db81c0ca27fb81c0c8281381c0c6283381c0c4284b81c0c3286381c0c1288381c0bf289b81c0be28b381c0bc28d381c0bb28f381c0b9291381c0b7293381c0b5295b81c0b3298381c0b129b381c0af29db81c0ac2a0b81c0aa2a3b81c0a82a6b81c0a62a9381c0a32abb81c0a12adb81c09f2afb81c09e2b1381c09c2b3381c09c2b4b81c09b2b6381c09b2b7b81c09b2b9381c09b2ba381c09b2bbb81c09c2bd381c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12986 :=
  Segment.checked (readColumns 128 0x91381c044290381c04228f381c04028db81c03e28cb81c03c28b381c03a289b81c08c460e0e20e0702311837386381c08b458d4e0ee0702d56a8a450d1206e0702d56a8a450cd1fae07032d96b55aa25123257bb81c0d3658c4ddee07036d96303680c05b42f171b81c02f274b81c02f277381c02e279381c02f27bb81c02f27db81c02f27fb81c030281381c030283381c031284b81c032286b81c033287b81c034289381c03528a381c03728b381c03828bb81c03a28c381c03c28d381c03e28d381c04028db81c04228e381c04528e381c04728e381c04a28db81c04c28db81c04f28cb81c05328bb81c05628ab81c059289b81c05d288b81c060287b81c064286381c068285381c06c284381c071283381c075282381c07a281b81c07f280b81c08327fb81c08827eb81c08e27e381c09327d381c09927cb81c09e27bb81c0a427b381c0aa27a381c0b1279381c0b8277b81c0c0275b81c0c9271381c0da20000000000000000000000000000000068ae05b2b31702c45c4e0702bc9c8e0702b89cce0702b89d0e0702bc9d4e0702c09d6e0702c49d8e0702c89d8e0702d09d8e0702dc9d8e0702e49d8e0702f49d4e0703009d0e0703149cce0703289c6e0703409c0d9182bbc60ce6183b81c0de284381c0da284b81c0d6285381c0d2285381c0cf285b81c0cc285b81c0c8286381c0c5286381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨144,152,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13745 :=
  Segment.checked (readColumns 128 0x21ae0702fca1ae0702f0a1ae0702e8a18e0702dca18e0702d4a16e0702cca14e0702c0a14e0702b8a12e0702b0a10e0702a8a0ee0702a0a0ce07029ca0ae070294a08e07028ca06e070288a04e070280a00e07027c9fce0702789fae0702749f6e0702709f2e07026c9eee0702689eae0702689e6e0702649e0e0702649dce0702649d6e0702649d0e0702649cce0702689c6e0702689c09b16ea705b29d16aa785a0a0165a88586a515c2a84001e4e0703689fce070358a0ee070350a1ce070348a2ae070340a36e070338a42e070334a4ce070330a56e07032ca5ee070328a68e070328a70e070324a78e070324a7ee070324a86e070324a8ce070324a92e070324a98e070328a9ee070328aa4e07032caa8e070330aace070330ab2e070334ab4e070338ab8e07033cabce070340abee070348ac0e07034cac0e070350ac2e070358ac2e07035cac2e070364ac2e070368ac2e070370ac0e070378ac0e01afb8c6bce81aebb06b6f14e22cab2f550218aaefb51a0caa90052a04aa306531fca9b0d539f4a9115539eca851e539e894c791529dc546771509d85d6e07035d3677379b81c0d14a1e0df2e0703351a7b37eb81c0cb281381c0c8283381c0c6284b81c0c4286b81c0c2288b81c0c028a381c0bf28c381c0bd28e381c0bb290381c0b9292381c0b6294b81c0b4296b81c0b2299381c0af29c381c0ad29eb81c0aa2a1b81c0a82a4381c0a52a6b81c0a22a9381c0a02abb81c09d2ae381c09b2b0381c0992b2381c0982b3b81c0972b5381c0972b6b81c0962b8b81c0962b9b81c0972bb381c0972bcb81c0982be381c0992bf381c09a2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13328 :=
  Segment.checked (readColumns 128 0x248e070100a44e0700f4a40e0700eca3ae0700e4a36e0700e0a30e0700d8a28e0702291434388b81c08a450cce1ae0702251231384b81c0b45a2211030482381c0b45a221102f47f381c0ca652d16887438b95eee07034d962d377b81c0db658b0da02c16d0ac5c6e0700ac9d2e0700ac9dce0700ac9e4e0700ac9eee0700ac9f6e0700b09fee0700b0a04e0700b4a0ae0700b8a10e0700bca16e0700c0a1ae0700c4a1ee0700cca22e0700d0a24e0700d8a26e0700e0a28e0700e8a2ae0700f0a2ce0700f8a2ce070100a2ce07010ca2ce070114a2ae070120a2ae07012ca28e070138a24e070144a22e070150a1ee070160a1ae070170a16e07017ca14e07018ca10e07019ca0ce0701b0a0ae0701c0a06e0701d4a04e0701e4a02e0701f89fee07020c9fce0702209fae0702389f8e07024c9f6e0702609f4e0702789f2e0702909eee0702a89ece0702c49e8e0702e09e2e0703009dae0703249c6e0703688000000000000000000000000000001a0b216c2b85beab171381c0a9272b81c0a9273b81c0a8274b81c0a9275b81c0a9276b81c0aa277381c0ab277b81c0ad278381c0af278381c0b1278381c0b4278381c0b7277b81c0ba276b81c0be275381c0c3273b81c0c8272381c0cf282be9c0d92853bc614e5185b81c0dd285b81c0d9286381c0d5286381c0d1286b81c0ce286b81c0ca286b81c0c7286b81c0c4287381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨144,152,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13424 :=
  Segment.checked (readColumns 128 0x84381c0c1284381c0bf284381c0bc283b81c0ba283b81c0b8283b81c0b5283381c0b3283381c0b1282b81c0af282b81c0ad282381c0ab281b81c0a9281381c0a7280b81c0a5280b81c0a427fb81c0a227f381c0a127e381c0a027db81c09f27cb81c09d27c381c09c27b381c09b27a381c09b279381c09a278381c099277381c099276381c098274b81c098273b81c098272381c0992702645bc9916da685ae9b169a7059c9e163a7c57ea215a298401e4e0703689fce070358a0ee070350a1ee070344a2ce07033ca38e070338a42e070330a4ee07032ca58e070324a62e070320a6ae07031ca72e07031ca7ae070318a82e070318a88e070314a90e070314a96e070314a9ce070318aa2e070318aa8e070318aace07031cab2e070320ab6e070320abae070324abee070328ac0e070330ac2e070334ac4e070338ac6e070340ac8e070344ac8e07034cacae070354acae070358acae070360acae070368ac8e070370ac8e070378ac6e11b13946c2e91afbb86baf21adbdc6b2fd1ab4086a7081a843c697161a2c7c66f2f1075b81c0d6279381c0d027c381c0cc27e381c0c9280381c0c6281b81c0c4283b81c0c3285381c0c1287381c0bf288b81c0be28a381c0bc28c381c0ba28db81c0b928fb81c0b7291b81c0b5293b81c0b3296381c0b1298b81c0af29bb81c0ad29eb81c0ab2a1b81c0a92a4b81c0a72a7381c0a52aa381c0a32ac381c0a12aeb81c09f2b0b81c09e2b2381c09d2b4381c09d2b5b81c09c2b7381c09c2b8b81c09c2ba381c09c2bbb81c09c2bd381c09d2be381c09e2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13030 :=
  Segment.checked (readColumns 128 0x90b81c04128fb81c03f28eb81c03d28db81c08e470ece32e0702351a3938b381c08c460dce26e07022d1636388381c08a450d0e18e0702291433384381c0b55aa251231481b81c0b45a221103047eb81c0ca652d16888440bd5eee07034d942e377b81c0db650b4da02d16c8b05c6e0700b09d0e0700b09dae0700b09e4e0700b09ece0700b09f4e0700b09fce0700b4a04e0700b4a0ae0700b8a10e0700bca18e0700c0a1ce0700c4a20e0700cca24e0700d0a28e0700d8a2ce0700dca2ee0700e4a30e0700eca30e0700f4a32e070100a32e070108a32e070114a32e07011ca32e070128a30e070134a2ce070140a28e07014ca26e07015ca22e070168a1ee070178a1ae070188a16e070198a12e0701a8a10e0701bca0ce0701cca08e0701e0a06e0701f4a02e070208a00e07021c9fce0702309fae0702449f6e07025c9f4e0702749f0e07028c9eee0702a49eae0702c09e6e0702dc9e0e0702fc9d8e0703249c4e0703648000000000000000000000000000000019eb816bacc5bcb0171381c0af272381c0ae273381c0ae273b81c0ae274b81c0af275381c0b0275b81c0b2276381c0b4276381c0b6276381c0b9275b81c0bc275381c0c0274381c0c4273381c0c9271b81c0d0270364602f21813a4606e0182381c0db282b81c0d7283381c0d4283b81c0d0283b81c0cd284381c0ca284381c0c7284381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨152,160,192,208,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13852 :=
  Segment.checked (readColumns 128 0x220e0702f8a20e0702f0a20e0702e4a1ee0702dca1ee0702d0a1ce0702c8a1ce0702bca1ae0702b4a1ae0702aca18e0702a4a16e07029ca14e070294a14e07028ca12e070284a10e07027ca0ce070278a0ae070270a06e07026ca04e070268a00e0702649fce0702609fae07025c9f6e0702589f2e0702549eee0702509e8e0702509e4e07024c9dee07024c9d8e07024c9d4e0702509cee0702509c8e0702509c09516f2585b49716b2605a2991652685869c15d27c560a3107a381c0da27fb81c0d6284381c0d4287b81c0d128ab81c0cf28db81c0ce290b81c0cc293381c0cb295b81c0ca297b81c0c929a381c0c829c381c0c729e381c0c729fb81c0c72a1b81c0c72a3381c0c72a4b81c0c72a6381c0c72a7b81c0c82a8b81c0c82aa381c0c92ab381c0ca2ac381c0cb2ad381c0cc2ae381c0cd2aeb81c0ce2af381c0d02afb81c0d12b0381c0d32b0381c0d42b0b81c0d62b0b81c0d72b0b81c0d92b0381c0da2b0381c0dc2afb81c0de2afb806bce41ae3a06b6ed1acbc86aef71aabf1388b2a940940872a742144842a543d46812a2c5d487f29ec89487e2519f05447b14f9e85dae070359347b379b81c0d1499f4df0e070339168137e381c0cb280381c0c9282381c0c7284381c0c5285b81c0c4287b81c0c2289381c0c028b381c0be28d381c0bc28eb81c0ba290b81c0b8293381c0b5295381c0b3297b81c0b029ab81c0ad29d381c0aa2a0381c0a82a2b81c0a52a5381c0a22a8381c09f2aa381c09c2acb81c0992aeb81c0972b0b81c0962b2381c0962b3b81c0952b5381c0952b6b81c0952b8381c0962b9b81c0962bb381c0972bc381c0982) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13263 :=
  Segment.checked (readColumns 128 0x93381c045292381c043291381c041290381c03f28eb81c03d28d381c03b28bb81c03928a381c08c460e0e20e07022d1636386381c08b458d4e10e0702d56a8a450d1206e0702d56a89448c91fae07032d96b55aa25123157b381c0d5650c4ddae07037596303688bc5ba2f172381c02f275381c02e277381c02e279b81c02f27bb81c02f27db81c02f27fb81c030281b81c030283381c031284b81c032286381c033287381c035288381c036289381c03828a381c03928ab81c03b28bb81c03d28bb81c03f28c381c04128cb81c04328cb81c04628cb81c04828c381c04b28c381c04e28bb81c05128ab81c054289b81c057288b81c05b287b81c05e286b81c062285b81c066284b81c06a283b81c06e282b81c073282381c077281381c07c280381c08127fb81c08527eb81c08a27e381c09027db81c09527cb81c09b27c381c0a027bb81c0a627ab81c0ac27a381c0b3279381c0ba277b81c0c2275b81c0cc2000000000000000000000000000000064af05aab416e2c05c0ae172381c0ad273381c0ac274b81c0ac275b81c0ad276381c0ad277381c0ae277b81c0b0278381c0b2278381c0b4278b81c0b6278381c0b9277b81c0bd276b81c0c1275381c0c5273b81c0cb271b81c0d1284bd1c0dd2863ac618e0186b81c0db287381c0d6287381c0d2287b81c0cf287b81c0cb288381c0c8288381c0c4288381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨152,160,208,224,88064,93184⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13674 :=
  Segment.checked (readColumns 128 0x85b81c0c1285b81c0bf285b81c0bc285381c0b9285381c0b7285381c0b4285381c0b2284b81c0b0284b81c0ae284381c0ab284381c0a9283b81c0a7283381c0a5283381c0a3282b81c0a1282381c0a0281b81c09e280b81c09d280381c09b27f381c09a27eb81c09927db81c09827cb81c09727bb81c09627b381c09527a381c094279381c094277b81c093276b81c093275381c093274381c093272b81c093271381c09326fa505b89416c2545a696166a5c58c9815ea6856c9c107ab81c0da27fb81c0d6284381c0d3288381c0d128b381c0cf28e381c0cd291381c0cb293b81c0c9296381c0c8298381c0c729ab81c0c629cb81c0c529eb81c0c42a0b81c0c32a2381c0c32a3b81c0c32a5b81c0c32a7381c0c32a8381c0c32a9b81c0c42ab381c0c42ac381c0c52ad381c0c62ae381c0c72af381c0c82b0381c0c92b0b81c0cb2b1381c0cc2b1b81c0ce2b1b81c0cf2b2381c0d12b2381c0d32b2381c0d52b2381c0d62b2381c0d82b2381c0da2b1b81c0dc2b1381c0de2b0b846c0e51afba86baee1ae3cc6b2f81abbf86a9041a8c2869b111a4460681221076381c0d5279381c0cf27bb81c0cc27db81c0c927f381c0c7281381c0c5282b81c0c4284381c0c2285b81c0c1287381c0bf289381c0bd28ab81c0bc28c381c0ba28e381c0b8290381c0b7292381c0b5294b81c0b3297381c0b1299b81c0ae29cb81c0ac29fb81c0aa2a2b81c0a82a5b81c0a52a8381c0a32aab81c0a12ad381c09f2af381c09e2b0b81c09d2b2b81c09c2b4381c09b2b5b81c09b2b7381c09b2b8b81c09b2ba381c09b2bb381c09c2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 12962 :=
  Segment.checked (readColumns 128 0x246e07011ca42e070114a3ee07010ca3ae070104a36e070241203f38c381c08f478f4e2ae0702391c3b389381c08d468e4e1ee0702311838385b81c08b458d8e0ee0702d96c8b458d5204e0702d56a8a450d11f8e07032d96b55aa29143357ab81c0d6648c8ddae07037596313688c05b830172381c02f274b81c02f277381c02f279381c02f27bb81c02f27db81c03027fb81c030281381c031283381c031284b81c032286381c033287b81c034289381c03628a381c03728b381c03928bb81c03b28cb81c03c28d381c03e28db81c04128e381c04328e381c04528e381c04828e381c04a28e381c04d28db81c05028cb81c05328bb81c05628ab81c05a289b81c05d288b81c061287b81c065286b81c069285381c06d284381c071283381c076282381c07a281381c07f280b81c08427fb81c08927eb81c08e27db81c09427d381c09927c381c09f27bb81c0a527ab81c0ab279b81c0b2278b81c0b9277381c0c1275381c0cc2000000000000000000000000000000000069ae85b6b61702cc5c6e0702c89cae0702c89cee0702c89d0e0702c89d4e0702cc9d6e0702d49d6e0702dc9d8e0702e49d8e0702ec9d6e0702f89d4e0703089d0e0703189cae0703309c6e0703489c0dd1823b460ae2183381c0dd283b81c0d9284381c0d5284381c0d1284b81c0ce285381c0ca285381c0c7285b81c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨152,160,192,208,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13733 :=
  Segment.checked (readColumns 128 0x218e070300a18e0702f4a18e0702eca16e0702e0a16e0702d8a14e0702d0a14e0702c8a12e0702bca12e0702b4a10e0702aca0ee0702a4a0ce07029ca0ae070298a08e070290a06e070288a04e070280a02e07027c9fee0702789fae0702749f8e0702709f4e07026c9f0e0702689ece0702649e8e0702609e4e0702609e0e07025c9dae07025c9d6e07025c9d0e0702609cae0702609c4e0702609c09916e2685b29b16a2705a09e165280584a215c29c4001eae070364a00e070358a10e07034ca20e070344a2ee07033ca3ae070338a44e070330a4ee07032ca58e070328a62e070324a6ae070324a72e070320a7ae070320a82e070320a8ae070320a90e070320a96e070320a9ce070324aa2e070324aa6e070328aace070328ab0e07032cab4e070330ab8e070334abce070338abee07033cac2e070344ac4e070348ac4e07034cac6e070354ac6e070358ac6e070360ac6e070364ac6e07036cac6e070374ac4e01b0b846c2e51afba46bcee1ae3cd368a2ad3e13e852ac3f542832aac0946802a9425487e2a7441487c2a4c5d487b2a148548792519e05447714f1dc5dae070355307837a381c0d0491e8df2e070335147d37eb81c0ca280b81c0c8282b81c0c6284b81c0c4286381c0c2288381c0c0289b81c0be28bb81c0bc28db81c0ba28fb81c0b8291b81c0b6293b81c0b4295b81c0b1298381c0af29b381c0ac29db81c0aa2a0b81c0a72a3b81c0a52a6381c0a22a8b81c0a02ab381c09d2adb81c09a2afb81c0992b1b81c0982b3381c0972b4b81c0972b6b81c0962b8381c0962b9b81c0972bab81c0972bc381c0982bdb81c0992) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 13304 :=
  Segment.checked (readColumns 128 0x93381c043292381c040291381c03e28fb81c08e470f0e3ae0702351a3a38d381c08c460e0e2ee070231183738a381c08b458d4e20e0702291433386381c0b55aa251232484381c0b55aa251231481b81c0b45a221103047eb81c0ca652d16888440bd5ece070355902e376b81c0dd650b4da22c16e0b05c8e0700b09d2e0700b09dce0700b09e4e0700b09eee0700b09f6e0700b09fee0700b4a04e0700b8a0ce0700b8a10e0700bca16e0700c4a1ae0700c8a1ee0700cca22e0700d4a26e0700dca28e0700e0a2ae0700e8a2ce0700f0a2ce0700fca2ce070104a2ce07010ca2ce070118a2ce070120a2ae07012ca28e070138a26e070144a22e070154a1ee070160a1ae070170a18e070180a14e070190a10e0701a0a0ee0701b0a0ae0701c0a06e0701d4a04e0701e8a02e0701fc9fee0702109fce0702249fae0702389f8e07024c9f6e0702649f2e07027c9f0e0702949eee0702ac9eae0702c89e6e0702e49e0e0703049d6e07032c800000000000000000000000000000001a4b416d2c05c0ae171b81c0ac272b81c0ac274381c0ac275381c0ac275b81c0ad276b81c0ae277381c0af277b81c0b1277b81c0b3278381c0b6277b81c0b9277381c0bc276381c0c0275381c0c5273381c0ca271b81c0d1282bd9c0dd284bb0612e1185381c0dc285381c0d8285b81c0d4285b81c0d0286381c0cc286381c0c9286381c0c6286381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨152,160,208,224,93184,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13442 :=
  Segment.checked (readColumns 128 0x83b81c0c3283b81c0c0283b81c0be283381c0bb283381c0b9283381c0b7282b81c0b4282b81c0b2282381c0b0282381c0ae281b81c0ac281b81c0aa281381c0a8280b81c0a6280381c0a427fb81c0a327f381c0a127eb81c0a027db81c09f27d381c09e27c381c09c27bb81c09b27ab81c09a279b81c09a278b81c099277b81c098276b81c098275b81c097274b81c097273381c097271b81c09727025c5bc9816d2645ac9916926c59a9c16327857ca0159a90401eae070364a00e070358a12e07034ca20e070344a2ee07033ca3ae070334a46e07032ca50e070328a5ae070320a64e07031ca6ce070318a76e070318a7ee070314a84e070314a8ce070310a92e070310a9ae070310aa0e070310aa6e070314aaae070314ab0e070318ab4e070318ab8e07031cabce070320ac0e070324ac4e070328ac6e070330ac8e070334acae07033cacce070340acce070348acee070350acee070354acee07035cacee070364acce07036cacce070374acae01b238c6c6e71b13ac6c0f01af3d46b8fa1ad3fc6af051aa42c6a1121a5c6468b231076381c0d4279b81c0ce27c381c0cb27e381c0c827fb81c0c6281b81c0c4283381c0c2284b81c0c0286b81c0bf288381c0bd289b81c0bc28b381c0ba28d381c0b828eb81c0b7290b81c0b5292b81c0b3295381c0b1297b81c0af29a381c0ad29d381c0ab2a0381c0a92a3b81c0a72a6b81c0a52a9381c0a32abb81c0a12ae381c09f2b0381c09e2b1b81c09d2b3b81c09d2b5381c09c2b6b81c09c2b8381c09c2b9b81c09c2bb381c09c2bcb81c09d2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 13008 :=
  Segment.checked (readColumns 128 0x244e070114a40e070245224238fb81c09048100e3ae07023d1e3e38db81c08e470f0e30e0702351a3a38ab81c08c460e0e24e07022d1636387b81c08b458d4e16e0702d56a8a450cd20ee0702d56a89448c9204e0702d56a89448c51f8e07032994b45a221103057b381c0d6640bcddae070375942e3688b45b62d171b81c02d274b81c02c276b81c02c279381c02c27b381c02d27d381c02d27f381c02d280b81c02e282b81c02f284381c030285b81c031287381c032288b81c033289b81c03528a381c03628b381c03828bb81c03a28c381c03c28cb81c03e28cb81c04028d381c04328d381c04528cb81c04828cb81c04a28c381c04d28bb81c05028ab81c054289b81c057288b81c05b287b81c05f286b81c063285b81c067284b81c06b284381c06f283381c074282381c078281381c07d280b81c08227fb81c08727f381c08d27e381c09227db81c09827cb81c09d27c381c0a427b381c0aa27ab81c0b1279381c0b8277b81c0c1275b81c0cb20000000000000000000000000000000000682e85b2b516facc5c4e0702c89c8e0702c49cce0702c49d0e0702c89d2e0702cc9d4e0702d09d6e0702d89d6e0702e09d6e0702ec9d4e0702f89d2e0703089cee0703189cae07032c9c6e0703489c0dd1803bc602e5181381c0de281b81c0da282381c0d6282b81c0d2282b81c0cf283381c0cc283381c0c9283b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨144,160,192,224,77824,98304⟩ := (cutF 88064 (cutA 152 (cutB 208 (cutF 82944 b0_ok b1_ok) (cutF 82944 b2_ok b3_ok)) (cutF 82944 (cutB 208 b4_ok b5_ok) (cutB 208 b6_ok b7_ok))) (cutA 152 (cutF 93184 (cutB 208 b8_ok b9_ok) (cutB 208 b10_ok b11_ok)) (cutF 93184 (cutB 208 b12_ok b13_ok) (cutB 208 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
