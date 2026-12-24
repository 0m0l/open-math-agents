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
def b0 : Box := ⟨144,152,224,240,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 14248 :=
  Segment.checked (readColumns 128 0x218e070300a18e0702f4a18e0702eca18e0702e0a18e0702d8a18e0702cca18e0702c4a18e0702b8a16e0702b0a16e0702a4a16e07029ca14e070294a12e07028ca12e070284a10e07027ca0ee070274a0ce070270a0ae070268a06e070264a04e07025ca00e0702589fee0702549fae07024c9f6e0702489f2e0702449eee0702409eae0702409e6e07023c9e2e0702389dce0702389d8e0702389d2e0702349cce0702349c6e0702349c08e16e2385ae8e168a3c5948f16124057691179381c0db58a50dfae07035d4a9b383381c0d4287381c0d128a381c0cf28d381c0cc290381c0c9292b81c0c7295381c0c5297381c0c3299b81c0c229bb81c0c029db81c0bf29f381c0be2a1381c0bd2a2b81c0bd2a4381c0bd2a5b81c0bd2a7381c0bd2a8b81c0bd2a9b81c0be2ab381c0be2ac381c0bf2ad381c0c02ae381c0c12aeb81c0c32afb81c0c52b0381c0c72b0b81c0c82b0b81c0ca2b1381c0cc2b1381c0ce2b1b81c0d02b1b81c0d22b1b81c0d42b1381c0d62b1381c0d92b0b81c0db2b0b81c0dd2b03806bee31aeb9c6b8ec1ad3c46b0f61aabec6a5011a7c1c6990d1a3c506831d174b81c0d6277b81c0cf27a381c0cb27c381c0c927e381c0c627fb81c0c5281381c0c3282b81c0c2284381c0c1285b81c0bf287381c0be288b81c0bd28ab81c0bc28c381c0ba28e381c0b9290381c0b7292381c0b6294b81c0b4297b81c0b229ab81c0b029db81c0ae2a0b81c0ac2a3b81c0aa2a6b81c0a82a9381c0a52ab381c0a32ad381c0a22aeb81c0a12b0b81c09f2b2381c09f2b3b81c09e2b5381c09e2b6b81c09e2b7b81c09e2b9381c09e2bab81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12854 :=
  Segment.checked (readColumns 128 0x90381c04928f381c04728e381c04528d381c04328bb81c04128ab81c03f289381c08f478f4e1ce0702391c3c385b81c08d468e8e0ee0702351a39381381c0b65b231183847eb81c0cb65ad96c8c460dd5ece0703499a36377381c0db660d4da23416d8d05c8e0700cc9d2e0700cc9dce0700cc9e6e0700cc9eee0700cc9f6e0700cc9fee0700d0a06e0700d0a0ce0700d4a14e0700d8a1ae0700dca20e0700e0a26e0700e4a2ce0700e8a32e0700f0a36e0700f4a3ae0700fca3ee070104a40e07010ca42e070114a44e07011ca46e070128a48e070130a48e07013ca48e070148a46e070154a42e070160a3ee07016ca3ae070178a34e070188a2ee070198a28e0701a8a24e0701b8a1ee0701c8a18e0701d8a12e0701e8a0ce0701fca08e070210a04e0702249fee0702389fae07024c9f6e0702609f2e0702789eee0702909eae0702a89e6e0702c49e0e0702e09dce0703009d4e0703249c4e070368a5719195458651141934486471019044063b1018c448400000000000000000000000001a2be16d2e45c0b6171381c0b5272381c0b5272b81c0b5273381c0b6273b81c0b7274381c0b8274b81c0ba274b81c0bc274b81c0bf274381c0c3273b81c0c6272b81c0cb271b81c0d1270368602f0181b9c608e0182b81c0db283381c0d7284381c0d3284b81c0d0284b81c0cc285381c0c9285b81c0c6286381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨144,152,224,240,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 14090 :=
  Segment.checked (readColumns 128 0x212e070308a12e0702fca12e0702f0a12e0702e8a12e0702dca12e0702d4a10e0702c8a10e0702c0a10e0702b8a0ee0702b0a0ee0702a4a0ce07029ca0ce070294a0ae07028ca0ae070284a08e070280a04e070278a02e070270a00e07026c9fce0702689fae0702609f6e07025c9f4e0702589f0e0702549ece0702509e8e07024c9e4e07024c9e0e0702489dae0702449d6e0702449d2e0702449cce0702409c6e0702449c09116ea445b09116a24859a9316324c57e9415ba585e4e07036d569b37f381c0d7283b81c0d4287381c0d128ab81c0cf28db81c0cc290b81c0ca293381c0c8295b81c0c6298381c0c429a381c0c329c381c0c229e381c0c02a0381c0c02a1b81c0bf2a3b81c0bf2a5381c0be2a6b81c0be2a8381c0be2a9b81c0bf2aab81c0bf2abb81c0c02ad381c0c12ae381c0c22af381c0c32afb81c0c42b0b81c0c62b1381c0c82b1b81c0c92b1b81c0cb2b2381c0cd2b2381c0cf2b2b81c0d12b2b81c0d32b2b81c0d52b2b81c0d72b2381c0d92b2381c0db2b1b81c0de2b13806c2e41afba46bced1ae3c86b4f71abbf06ab021a942069d0e1a54546871e174b81c0d5278381c0cf27ab81c0cb27cb81c0c827eb81c0c5280381c0c3281b81c0c2283381c0c0284b81c0bf286381c0be287b81c0bd289b81c0bb28b381c0ba28cb81c0b928eb81c0b7290b81c0b6292b81c0b4295b81c0b2298381c0b129b381c0af29e381c0ad2a1b81c0ab2a4b81c0a92a7381c0a72a9b81c0a52ac381c0a42ae381c0a22afb81c0a12b1381c0a02b3381c09f2b4b81c09f2b6381c09e2b7b81c09e2b8b81c09f2ba381c09f2bbb81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12740 :=
  Segment.checked (readColumns 128 0x23ee07011ca3ce070114a38e07010ca34e070104a2ee0700fca2ae0700f4a24e0702391c3b387381c08d468e8e16e0702311838383b81c0b65b2311837481381c0b65b22d163547eb81c0cb65ad56a8a450d15ece07034d9633377381c0db658ccda03216d0c45c6e0700c49d2e0700c49dce0700c49e4e0700c49ece0700c49f4e0700c49fce0700c4a04e0700c8a0ce0700c8a12e0700cca18e0700d0a1ee0700d4a24e0700dca2ae0700e0a30e0700e4a34e0700eca38e0700f4a3ae0700fca3ee070104a40e07010ca42e070114a42e070120a44e070128a44e070134a42e070140a40e07014ca3ce070158a38e070164a34e070174a2ee070180a2ae070190a24e0701a0a20e0701b0a1ae0701c0a16e0701d0a10e0701e4a0ce0701f8a08e070208a02e07021c9fee0702309fae0702489f6e07025c9f2e0702749eee07028c9ece0702a49e8e0702c09e2e0702dc9dee0702fc9d6e0703249c4e070368800000000000000000000000000000000019ebe16cae45beb6171381c0b5271b81c0b4272b81c0b4273381c0b5273b81c0b6274381c0b7274381c0b9274b81c0bc274381c0bf274381c0c2273381c0c6272b81c0cb271b81c0d12703685faf217fba4602e0181381c0dc281b81c0d8282381c0d4282b81c0d1283381c0ce283b81c0cb284381c0c7284381c0c42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨144,152,240,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14312 :=
  Segment.checked (readColumns 128 0x20ae070310a0ae070304a0ae0702fca0ce0702f0a0ce0702e4a0ce0702dca0ce0702d0a0ce0702c8a0ce0702c0a0ce0702b4a0ce0702aca0ce0702a4a0ae070298a0ae070290a08e070288a06e070280a04e070278a02e070274a00e07026c9fee0702689fce0702609f8e07025c9f6e0702589f2e0702509f0e07024c9ece0702489e8e0702449e4e0702409e0e0702409dae07023c9d6e07023c9d0e0702389cce0702389c6e0702349c08d16ea345b08d1692345968e161a385788f179381c0db59a44dfae07035d5495383381c0d4287381c0d128ab81c0ce28db81c0cb290b81c0c8293381c0c5295b81c0c3297b81c0c129a381c0be29c381c0bd29e381c0bb2a0381c0ba2a1b81c0b92a3b81c0b82a5381c0b82a6b81c0b72a8381c0b82a9381c0b82aab81c0b82ac381c0b92ad381c0ba2ae381c0bb2af381c0bc2b0381c0bd2b0b81c0bf2b1381c0c12b1b81c0c32b2381c0c52b2b81c0c72b2b81c0ca2b3381c0cc2b3381c0ce2b3381c0d02b3381c0d22b3381c0d52b3381c0d72b2b81c0d92b2381c0dc2b1b81c0de2b13846c2e61b03a86bcef1ae3d06b4f91abbfc6ab051a8c2c69d121a4471d0e070354e7f2977381c0ce379381c0ca27b381c0c627cb81c0c427e381c0c227fb81c0c0281381c0bf282b81c0be284381c0bc285b81c0bc286b81c0bb288381c0ba289b81c0b928b381c0b828cb81c0b728eb81c0b6290b81c0b5293381c0b4295b81c0b2298b81c0b129cb81c0b02a0381c0ae2a3b81c0ad2a6b81c0ab2a9381c0aa2ab381c0a82ad381c0a72aeb81c0a62b0b81c0a52b2381c0a42b3b81c0a42b5381c0a32b6b81c0a32b7b81c0a32b9381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13235 :=
  Segment.checked (readColumns 128 0x8db81c04c28d381c04928cb81c04728bb81c09349914e2ae0702492443389381c09148904e20e070241203f386b81c08f478f8e12e0702391c3c382b81c0b75ba391c3b480b81c0b75ba351a3a47e381c0cb65ad96c8c460e15ece0703519837377381c0dc660d8da23616d0d45c6e0700d49d0e0700d09dae0700d09e4e0700d09ece0700d09f4e0700d09fce0700d4a04e0700d4a0ae0700d8a10e0700d8a18e0700dca1ee0700e0a24e0700e4a2ae0700e8a2ee0700f0a34e0700f4a3ae0700fca3ee070104a44e07010ca48e070114a4ae07011ca4ce070124a4ee070130a4ee070138a50e070144a4ee070150a4ce07015ca48e070168a44e070178a3ee070184a38e070194a32e0701a4a2ce0701b4a26e0701c4a1ee0701d4a18e0701e4a12e0701f8a0ce07020ca08e07021ca02e0702349fee0702489f8e07025c9f4e0702749eee07028c9eae0702a49e6e0702c09e0e0702dc9dae0702fca692175381c0c939bc5dc4e070368e710f19bc2c66d0819a41466702198bfc660fe1973f065afb195be8652fa193be464af91913e4640fa18ebec634fc18bbf862700186414400000000000000001aec016f2f45c0bb171381c0bb271b81c0bb272381c0bc272b81c0bd272b81c0bf272b81c0c2272b81c0c5272381c0c8272381c0cc271381c0d2270368401f0e317db81c0de27eb81c0da27f381c0d7280381c0d4280b81c0d0281381c0cd281b81c0ca282381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨144,152,240,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14123 :=
  Segment.checked (readColumns 128 0x80b81c0c6281381c0c3281381c0c1281381c0be281381c0bc281381c0b9281381c0b7281381c0b4281381c0b2281381c0af281381c0ad281381c0ab280b81c0a9280b81c0a7280b81c0a5280381c0a327fb81c0a127f381c09f27eb81c09e27db81c09c27d381c09b27cb81c09a27bb81c09827b381c09727a381c096279381c095278381c094277381c093276381c093275381c092274381c092272b81c091271b81c0912702445ba9016ca405a89116724458e9116024857093179381c0db57258dfce07035ca0ee070350a1ee070344a2ce070338a38e07032ca44e070324a4ee070318a58e070310a62e070308a6ae070300a72e0702f8a7ae0702f4a82e0702f0a8ae0702eca90e0702e8a96e0702e8a9ce0702e8aa2e0702e8aa8e0702e8aaee0702e8ab2e0702ecab8e0702ecabce0702f0ac0e0702f4ac2e0702fcac6e070304ac8e07030cacae070310acce070318acee070320acee07032cad0e070334ad0e07033cad0e070344ad0e07034cad0e070354ad0e070360acee070368acce070374acae01b238c6c6e71b13b06c0f01af3d46b8fb1acc006af061aa4306a1131a5475d0e070354e852a77381c0cd379b81c0c927bb81c0c527d381c0c327eb81c0c1280381c0bf281b81c0bd283381c0bc284b81c0bb286381c0ba287b81c0b9289381c0b828a381c0b728bb81c0b628db81c0b528f381c0b4291381c0b3293b81c0b2296381c0b1299381c0b029d381c0af2a1381c0ad2a4b81c0ac2a7b81c0aa2aa381c0a92ac381c0a82ae381c0a72afb81c0a62b1381c0a52b3381c0a52b4b81c0a42b6381c0a42b7b81c0a42b8b81c0a42ba381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 12995 :=
  Segment.checked (readColumns 128 0x8db81c0954a928e34e070251284738c381c09349914e2ee070249244338a381c09148904e24e070241203f388381c08f478f4e1ae0702391c3c384b81c08d468e8e0ae0702dd6e8d468e5202e0702d96c8c460dd1f8e07032d96b65b22d163657b381c0d4650d4ddce07037196343680cc5b433171b81c032274381c032276b81c032278b81c03227ab81c03227cb81c03227eb81c032280b81c033282381c033284381c034285b81c035287381c036288b81c03728a381c03828b381c03a28cb81c03b28db81c03d28f381c03f290381c040291381c043291b81c045292381c047292b81c04a292b81c04c292b81c04f292381c052291381c055290381c05828f381c05c28e381c05f28cb81c06328b381c067289b81c06b288b81c06f287381c073285b81c078284381c07c283381c081281b81c086280b81c08b27fb81c09027e381c09627d381c09c27c381c0a227b381c0a827a381c0af278b81c0b6277381c0be275381c0c8299475c4e070368e6914199c446650d198c2865f0819741465903195c0865301193c0064b00191c006430018f4006370118c408629051000000000000000000006b2fc5babc1702e85c4e0702e89c6e0702e89c8e0702ec9c8e0702f49cae0702fc9cae0703049cae0703109c8e0703209c6e0703309c4e0703489c0da100793985eee017cb81c0dc27db81c0d927eb81c0d527f381c0d227fb81c0cf280381c0cc280b81c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨152,160,224,240,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 14254 :=
  Segment.checked (readColumns 128 0x214e070308a14e0702fca14e0702f4a14e0702e8a14e0702dca14e0702d4a14e0702c8a14e0702c0a14e0702b4a14e0702aca12e0702a4a12e07029ca12e070290a10e070288a0ee070280a0ee070278a0ce070270a08e07026ca06e070264a04e070260a00e0702589fee0702549fae0702509f8e07024c9f4e0702489f0e0702449ece0702409e8e07023c9e4e0702389dee0702389dae0702349d6e0702349d0e0702309cae0702309c4e0702309be8c16da345ac8d1682385908e160a3c5729017a381c0da57a4cdfee07035d4899384381c0d3287b81c0d028b381c0ce28e381c0cb290b81c0c9293b81c0c6295b81c0c4298381c0c229a381c0c029c381c0bf29e381c0be2a0381c0bd2a1b81c0bc2a3b81c0bb2a5381c0bb2a6b81c0bb2a8381c0bb2a9381c0bc2aab81c0bc2abb81c0bd2acb81c0be2ae381c0bf2aeb81c0c02afb81c0c22b0381c0c32b0b81c0c52b1381c0c72b1b81c0c92b2381c0cb2b2381c0cd2b2b81c0cf2b2b81c0d12b2b81c0d32b2b81c0d52b2381c0d72b2381c0da2b1b81c0dc2b1381c0de2b0b846c0e51af3a86baef1adbcc6b0f91ab3f86a7041a8428699101a3c6467d2675381c0d4378381c0ce27a381c0ca27c381c0c827db81c0c627f381c0c4280b81c0c2282381c0c1283b81c0c0285381c0bf286b81c0be288381c0bc289b81c0bb28b381c0ba28d381c0b828eb81c0b7291381c0b5293b81c0b4296381c0b2299381c0b029c381c0ae29fb81c0ac2a2b81c0aa2a5b81c0a82a8381c0a52aab81c0a42acb81c0a22ae381c0a12b0381c0a02b1b81c09f2b3381c09e2b4b81c09e2b6381c09e2b7381c09e2b8b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12931 :=
  Segment.checked (readColumns 128 0x240e070130a3ee070128a3ae070120a36e070118a32e070110a2ee070245224238a381c09048100e22e07023d1e3e387381c08f478f4e14e0702391c3b383381c0b75ba351a3a480b81c0b75ba351a3947db81c0cb65ad96c8c460dd5eae0703599436376381c0dd660d8da43516e8d05c8e0700d09d2e0700d09dce0700d09e6e0700d09eee0700d09f6e0700d09fee0700d0a06e0700d4a0ce0700d4a14e0700d8a1ae0700dca20e0700e0a26e0700e4a2ce0700eca32e0700f0a36e0700f8a3ae0700fca3ee070104a42e07010ca44e070114a46e070120a48e070128a48e070134a4ae07013ca4ae070148a46e070154a44e070160a40e07016ca3ae07017ca36e070188a30e070198a2ae0701a8a24e0701b8a1ee0701c8a18e0701dca12e0701eca0ce070200a08e070210a02e0702249fee0702389fae0702509f6e0702649f0e07027c9ece0702949e8e0702ac9e4e0702c89e0e0702e49dae0703049d2e070330a5320196c58659131954406510e1934306470b190c2863d0a18d42c62b0e1000000000000000000000000069b045b6bc1702e45c4e0702e09c8e0702e09cae0702e09cce0702e49cee0702e89d0e0702f09d0e0702f89d0e0703049cee0703109cce0703209c8e0703349c4e07034c9c0dd1803b8602e3181381c0dd282381c0da282b81c0d6283381c0d2283b81c0cf284381c0cb284b81c0c8284b81c0c52) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨152,160,224,240,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14094 :=
  Segment.checked (readColumns 128 0x83b81c0c4283b81c0c1283b81c0be283b81c0bc283b81c0b9283b81c0b7283b81c0b4283b81c0b2283b81c0af283381c0ad283381c0ab283381c0a9282b81c0a7282b81c0a4282381c0a2281b81c0a0281381c09f280b81c09d280381c09c27f381c09a27eb81c09927e381c09827d381c09627c381c09527bb81c09427ab81c093279b81c092278b81c092277b81c091276381c091275381c090274381c090272b81c08f271381c08f26fa405b89016ba405a4911662445889215ea4c56a9517ab81c0da54a68e00e070358a12e07034ca20e070340a2ee070338a3ae07032ca44e070324a50e07031ca5ae070314a62e07030ca6ce070308a74e070300a7ce0702fca82e0702f8a8ae0702f8a90e0702f4a96e0702f4a9ee0702f4aa2e0702f4aa8e0702f4aaee0702f8ab2e0702fcab6e0702fcabae070300abee070304ac2e07030cac4e070314ac6e070318ac8e070320acae070328acce070330acce070338acee070340acee070348acee070350acee070358acce070360acce070368acae070374ac8e01b1b886c4e71b03ac6bef01aebd46b6fa1ac3fc6ab051a942c69d121a4c686832775381c0d3378381c0cd27ab81c0ca27cb81c0c727e381c0c527fb81c0c3281b81c0c1283381c0c0284b81c0be285b81c0bd287381c0bc288b81c0bb28a381c0b928c381c0b828db81c0b728fb81c0b5291b81c0b4294381c0b2296b81c0b0299b81c0af29cb81c0ad2a0381c0ab2a3b81c0a92a6b81c0a72a9381c0a52abb81c0a42ad381c0a22af381c0a12b0b81c0a02b2b81c0a02b4381c09f2b5b81c09f2b7381c09f2b8b81c09f2b9b81c09f2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12728 :=
  Segment.checked (readColumns 128 0x90381c04a28f381c04828eb81c09349918e36e070249244438cb81c09148904e2ce070241204038a381c08f478f8e22e0702391c3c387381c08d468e8e14e0702dd6e8d468e520ce0702d96c8c460e1202e0702d96c8b458d91f8e07032d96b65b22d163557ab81c0d6648d0dd8e07037596333688cc5b832172381c032274b81c031277381c031279381c03127b381c03127d381c03227f381c032281381c033282b81c033284b81c034286381c035287b81c036289381c03728ab81c03828bb81c03a28d381c03b28e381c03d28f381c03f28fb81c041290381c043290b81c046291381c048291381c04b291381c04d291381c050290381c05328fb81c05628eb81c05a28d381c05d28c381c06128ab81c064289381c068288381c06c286b81c071285b81c075284381c079283381c07e281b81c083280b81c08827fb81c08d27eb81c09227db81c09827cb81c09e27bb81c0a427ab81c0aa279b81c0b1278b81c0b8277381c0c1274b81c0cb200000000000000000000000000000000000068b005b4bb1702e45c4e0702e09c8e0702dc9cae0702e09cce0702e49cee0702e89cee0702f09d0e0702f89d0e0703049cee0703109cce0703209c8e0703349c4e07034c9c0dd17e3c05fce617fb81c0de280b81c0db281381c0d7281b81c0d3282381c0d0282b81c0cd283381c0ca283381c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨152,160,240,256,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14264 :=
  Segment.checked (readColumns 128 0x204e070318a06e070310a06e070304a06e0702f8a08e0702f0a08e0702e4a08e0702d8a08e0702d0a08e0702c4a08e0702bca08e0702b4a08e0702a8a08e0702a0a08e070298a06e070290a06e070288a04e070280a02e070278a00e0702709fee07026c9fce0702649f8e0702609f6e0702589f2e0702549f0e0702509ece07024c9e8e0702489e6e0702449e0e0702409dce07023c9d8e0702389d4e0702389cee0702349cae0702349c4e0702349be8c16da305ae8c1682305928d1612345748e17ab81c0da58a40e00e0703595094384381c0d3288381c0d028b381c0cd28e381c0ca291381c0c7293b81c0c4296381c0c2298b81c0c029ab81c0bd29cb81c0bb29eb81c0ba2a0b81c0b92a2b81c0b72a4381c0b72a5b81c0b62a7381c0b62a8b81c0b62aa381c0b62abb81c0b72acb81c0b72adb81c0b82aeb81c0b92afb81c0ba2b0b81c0bc2b1b81c0be2b2381c0c02b2b81c0c22b3381c0c42b3b81c0c62b3b81c0c82b4381c0cb2b4381c0cd2b4381c0cf2b4381c0d12b4381c0d42b4381c0d62b3b81c0d82b3381c0db2b3381c0dd2b2b806c6e41b13a06c0ed1afbc86baf71ad3f46b1031aac206a5101a6c65d2e07034ce8f2477381c0cd379381c0c927ab81c0c627c381c0c327db81c0c127f381c0bf280b81c0be282381c0bd283b81c0bc285381c0bb286381c0ba287b81c0b9288b81c0b828a381c0b728bb81c0b628db81c0b528f381c0b4291381c0b3293b81c0b2296b81c0b129ab81c0b029eb81c0ae2a2b81c0ad2a5b81c0ab2a8b81c0aa2aab81c0a92ac381c0a82ae381c0a72afb81c0a62b1b81c0a52b3381c0a42b4b81c0a42b5b81c0a42b7381c0a42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 13329 :=
  Segment.checked (readColumns 128 0x238e07013ca36e07025d2e4d38cb81c0954a928e30e070251284838b381c09349918e28e0702492444388b81c09148908e1ee0702412040386381c090480fce10e0702e1708f478f5208e0702dd6e8e470f1200e0702dd6e8d468e91f6e07033198b75ba351a3957a381c0d6648e0dd8e07037596373690d85ba36172381c035274b81c035276b81c035279381c03527b381c03527d381c03527f381c035280b81c036282b81c036284381c037285b81c038287381c039288b81c03a28a381c03b28bb81c03d28d381c03e28e381c04028fb81c041290b81c043291b81c045292b81c047293381c04a293b81c04c294381c04f294381c051293b81c054293381c058292381c05b291381c05e28fb81c06228eb81c06528cb81c06928b381c06d289b81c071287b81c075286381c07a284b81c07e283381c083282381c088280b81c08d27f381c09227e381c09827cb81c09e27bb81c0a427a381c0aa279381c0b1278381c0b8276b81c0c129ac79d0e07032ce711419c43466f0919b41866b02199bfc664fd198bec65efa196be0658f81953dc650f61933d8648f6190bdc63ef718e3e0632f918b3ec624fd186404400000000000000001b0c216fafc5c0be171381c0be271b81c0bf272381c0c0272381c0c1272381c0c4272381c0c6272381c0ca271b81c0ce271381c0d4270374401ece117cb81c0dd27db81c0da27eb81c0d627f381c0d327fb81c0cf280b81c0cc281381c0c92) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨152,160,240,256,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 14098 :=
  Segment.checked (readColumns 128 0x1fee0703209fee0703149fee07030ca00e070300a00e0702f8a00e0702eca00e0702e0a02e0702d8a02e0702d0a02e0702c4a02e0702bca00e0702b4a00e0702a8a00e0702a0a00e0702989fee0702909fce0702889fae0702809f8e07027c9f6e0702749f4e0702709f2e0702689eee0702649ece0702609e8e07025c9e6e0702549e2e0702509dee07024c9dae07024c9d6e0702489d2e0702449cee0702449c8e0702409c4e0702409be9016e2405b08f169a4059a90162a4057c9115ba485eae0703695896380381c0d6284b81c0d3288381c0d028bb81c0cd28eb81c0ca291b81c0c8294381c0c5296b81c0c3299381c0c129b381c0bf29db81c0bd29fb81c0bc2a1381c0bb2a3381c0ba2a5381c0b92a6b81c0b82a8381c0b82a9b81c0b82ab381c0b82ac381c0b92adb81c0b92aeb81c0ba2afb81c0bb2b0b81c0bc2b1b81c0be2b2381c0bf2b3381c0c12b3b81c0c32b4381c0c52b4b81c0c72b4b81c0c92b5381c0cb2b5381c0ce2b5381c0d02b5381c0d22b5381c0d42b5381c0d72b4b81c0d92b4381c0dc2b4381c0de2b3b846cae51b23a86c6ee1b0bcc6bef91aebf86b5041abc286a9111a7c6dd2e07034ce932577b81c0cc39d4dde6e070320dece0703149f4e0703089fae070300a00e0702f8a06e0702f4a0ae0702eca10e0702e8a16e0702e4a1ce0702e0a20e0702dca26e0702d8a2ce0702d8a32e0702d4a38e0702d0a40e0702c8a48e0702c4a50e0702c0a5ce0702bca6ce0702b8a7ce0702b4a8ce0702b0a9ae0702a8aa4e0702a4aace0702a0ab4e07029cabce070298ac2e070298acae070294ad0e070290ad6e070290adce070290ae12894381c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 13081 :=
  Segment.checked (readColumns 128 0x8db81c0974b934e34e0702592c4b38cb81c0944a120e30e07024d264638b381c09249110e28e0702452242388b81c09048100e1ee07023d1e3e386381c08e470f0e10e0702dd6e8e470ed208e0702dd6e8d468e5200e07032d96b65b231183857db81c0cb65ad96c8c460dd5eae07035d9036376381c0dd658d4da23416e0cc5c6e0700cc9d0e0700cc9dae0700c89e2e0700c89eae0700c89f2e0700cc9fae0700cca00e0700cca08e0700d0a0ee0700d4a14e0700d8a1ae0700dca20e0700e0a26e0700e4a2ce0700e8a30e0700f0a36e0700f4a3ae0700fca40e070104a44e07010ca46e070114a48e070120a4ae070128a4ae070134a4ae070140a48e070148a46e070158a42e070164a3ce070170a38e070180a32e070190a2ce07019ca26e0701aca22e0701c0a1ce0701d0a16e0701e0a10e0701f4a0ce070208a06e07021ca02e0702309fce0702449f8e07025c9f4e0702749eee07028c9eae0702a49e6e0702c09e0e0702dc9dae0703009d2e07032ca671a19a44c6690e199c2c6630819841465f03196c04656ff1953f8650fd1933f4648fd1913f0640fd18ebf4634fe18bbfc6270118741440000000000000000001b0c116f2fc5c0be171381c0bd271b81c0be272381c0bf272381c0c1272381c0c3272381c0c6272381c0ca271b81c0ce271381c0d4270374401e2e417ab81c0de27c381c0db27cb81c0d827db81c0d427e381c0d127eb81c0ce27f381c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨144,152,224,240,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13908 :=
  Segment.checked (readColumns 128 0x20ae07030ca0ae070304a0ae0702f8a0ae0702f0a0ae0702e4a0ae0702dca0ae0702d4a0ae0702c8a08e0702c0a08e0702b8a06e0702b0a06e0702a8a04e0702a0a04e070298a02e070290a00e0702889fee0702849fae07027c9f8e0702789f6e0702709f2e07026c9f0e0702689ece0702649e8e0702609e6e07025c9e2e0702589dee0702589d8e0702549d4e0702549d0e0702509cae0702509c6e0702509c09416ea505b29516aa5459e96164a5c5829815d2645629c179381c0db27f381c0d7283b81c0d4287b81c0d128b381c0cf28e381c0cc291381c0ca293b81c0c8296381c0c7298b81c0c529ab81c0c429d381c0c329f381c0c22a0b81c0c12a2b81c0c02a4381c0c02a6381c0c02a7b81c0c02a8b81c0c02aa381c0c02abb81c0c12acb81c0c12adb81c0c22af381c0c32afb81c0c42b0b81c0c52b1381c0c72b2381c0c92b2b81c0ca2b2b81c0cc2b3381c0ce2b3381c0d02b3b81c0d22b3b81c0d42b3b81c0d62b3b81c0d82b3381c0da2b3381c0dc2b2b81c0de2b23846c6e61b0ba86c0ef1af3cc6b8f81ad3f86af031aa4246a1101a645868d1f174b81c0d5278b81c0ce27b381c0ca27d381c0c727f381c0c4280b81c0c2282381c0c1284381c0bf285b81c0be287381c0bc288b81c0bb28a381c0ba28bb81c0b828db81c0b728f381c0b6291381c0b4293b81c0b2296381c0b1298b81c0af29bb81c0ae29eb81c0ac2a2381c0aa2a5381c0a92a8381c0a72aab81c0a52ad381c0a42aeb81c0a22b0b81c0a12b2381c0a12b4381c0a02b5b81c09f2b7381c09f2b8b81c09f2ba381c09f2bb381c09f2bcb81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12767 :=
  Segment.checked (readColumns 128 0x23ee070114a3ae07010ca36e070241204038cb81c08f478f8e2ee0702391c3c38a381c08e470ece24e0702351a39387381c08c460dce16e07022d1636383b81c0b55aa291434481381c0b55aa29143347eb81c0cb65ad56a89448c95eee0703519431377381c0dc658c0da03016d0bc5c6e0700bc9d0e0700b89dae0700b89e4e0700b89ece0700b89f4e0700bc9fce0700bca02e0700c0a0ae0700c0a10e0700c4a16e0700c8a1ee0700cca22e0700d0a28e0700d8a2ee0700dca32e0700e4a36e0700eca38e0700f0a3ae0700fca3ce070104a3ee07010ca3ee070114a3ee070120a3ee07012ca3ee070138a3ae070144a38e070150a34e07015ca2ee07016ca2ae070178a26e070188a22e070198a1ce0701a8a18e0701b8a14e0701cca10e0701dca0ce0701f0a06e070204a04e070218a00e07022c9fce0702409f8e0702589f4e0702709f0e0702889eee0702a09eae0702bc9e4e0702d89dee0702f89d6e0703209c4e070364800000000000000000000000000000000019cbe16bae05bcb51702d05c6e0702d09cae0702d09cce0702d09cee0702d49d0e0702dc9d0e0702e49d0e0702ec9d0e0702f89cee0703089cce0703189cae07032c9c6e0703449c0da107dbb45fae117fb81c0dd280381c0d9280b81c0d6281381c0d2281b81c0cf282381c0cc282b81c0c9282b81c0c62) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨144,152,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13736 :=
  Segment.checked (readColumns 128 0x204e070314a04e07030ca04e070300a04e0702f8a04e0702eca02e0702e4a02e0702dca02e0702d4a00e0702c8a00e0702c0a00e0702b89fee0702b09fce0702a89fce0702a09fae0702989f8e0702949f6e07028c9f4e0702889f0e0702849eee07027c9eae0702789e8e0702749e4e0702709e2e07026c9dee0702689dae0702649d6e0702649d2e0702609cee0702609c8e0702609c4e07025c9be9816e2605b29816aa645a09a16526c5869c15da78566a01079b81c0da27fb81c0d6284381c0d3288381c0d128bb81c0ce28eb81c0cc291b81c0cb294381c0c9296b81c0c7299381c0c629bb81c0c529db81c0c429fb81c0c32a1b81c0c22a3381c0c22a5381c0c12a6b81c0c12a8381c0c12a9b81c0c12ab381c0c22ac381c0c22adb81c0c32aeb81c0c32afb81c0c42b0b81c0c52b1b81c0c62b2381c0c82b2b81c0ca2b3381c0cb2b3b81c0cd2b4381c0cf2b4381c0d02b4b81c0d22b4b81c0d42b4b81c0d62b4b81c0d82b4381c0db2b4381c0dd2b3b806cce31b2b9c6c8eb1b13c06c0f51af3e86b8ff1acc106ad0a1a9c4469d171a4c806793175381c0d5378b81c0cd27b381c0c927db81c0c627fb81c0c3281381c0c1283381c0bf284b81c0be286381c0bc287b81c0bb289381c0b928ab81c0b828c381c0b728e381c0b528fb81c0b4291b81c0b2294381c0b1296b81c0af299381c0ae29c381c0ac29fb81c0ab2a2b81c0a92a6381c0a82a8b81c0a62abb81c0a52adb81c0a32afb81c0a22b1b81c0a22b3381c0a12b5381c0a02b6b81c0a02b8381c0a02b9b81c09f2bb381c0a02bc381c0a02bdb81c0a12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12790 :=
  Segment.checked (readColumns 128 0x23ce070249244338eb81c09048100e36e07023d1e3e38cb81c08e470f0e2ee0702351a3a38a381c08c460e0e22e0702311837387381c08b458d4e16e0702d56a8a450d120ee0702d56a89448c9204e0702d56a89448c51fae07032994b45a221103057bb81c0d4648bcddee070371942e3678b45b22d171b81c02c274381c02c276b81c02c278b81c02c27ab81c02c27cb81c02c27eb81c02d280b81c02d282381c02e284381c02f285b81c030287381c031288381c032289b81c03328b381c03528c381c03728cb81c03828db81c03a28e381c03c28e381c03f28eb81c04128eb81c04328eb81c04628eb81c04928eb81c04c28db81c04f28cb81c05228bb81c05528ab81c059289b81c05c288b81c060287b81c064286b81c068285b81c06d284b81c071283b81c076282b81c07a282381c07f281381c084280381c08a27f381c08f27eb81c09527db81c09b27cb81c0a127c381c0a727b381c0ae279b81c0b5278381c0be276381c0c8271381c0d920000000000000000000000000000000000662f85acb816ead45c0b3171b81c0b3272381c0b3272b81c0b4273381c0b5273b81c0b6274381c0b8274381c0bb274381c0be273b81c0c1273381c0c5272381c0ca271b81c0d0270364401f2e317db81c0de27eb81c0db27f381c0d727fb81c0d4280381c0d1280b81c0ce280b81c0cb281381c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨144,152,240,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13943 :=
  Segment.checked (readColumns 128 0x7f381c0c827f381c0c527f381c0c327f381c0c027f381c0be27f381c0bb27fb81c0b927fb81c0b727f381c0b427f381c0b227f381c0b027f381c0ae27f381c0ab27eb81c0a927eb81c0a727e381c0a527db81c0a427d381c0a227cb81c0a127c381c09f27b381c09e27ab81c09d27a381c09b279381c09a278b81c099277b81c098276b81c097275b81c097274b81c096273b81c095272b81c095271381c0952702505ba9416ca505aa9416825459495161a585789715a2605e4e07036c9fce07035ca10e07034ca1ee070344a2ce070338a3ae07032ca44e070324a50e07031ca5ae070314a64e07030ca6ce070304a76e070300a7ee0702fca84e0702f4a8ce0702f4a94e0702f0a9ae0702f0aa0e0702ecaa6e0702ecaace0702ecab0e0702f0ab6e0702f0abae0702f4abee0702f8ac2e0702fcac6e070300acae070308acce070310acee070318ad0e07031cad2e070324ad2e07032cad4e070334ad4e070340ad4e070348ad4e070350ad4e070358ad4e070364ad2e07036cad0e070374acee01b33906cae81b23b46c4f21b03dc6bcfc1adc086b3081ab4386a5151a647dd0e070354e892b77b81c0cd37a381c0c827c381c0c527db81c0c227f381c0c0281381c0be282b81c0bc284381c0bb285b81c0b9286b81c0b8288381c0b7289b81c0b628b381c0b528cb81c0b428e381c0b3290381c0b2292381c0b1294381c0b0296b81c0af299b81c0ae29db81c0ad2a1b81c0ac2a5381c0ab2a8381c0aa2ab381c0a82ad381c0a82aeb81c0a72b0b81c0a62b2381c0a52b4381c0a52b5b81c0a42b7381c0a42b8b81c0a42ba4aa54e070290eed2b95b81c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 12738 :=
  Segment.checked (readColumns 128 0x8db81c0944a11ce32e07024d264538c381c0924910ce2ce070245224138a381c090480fce24e07023d1e3d387b81c08e470ece1ae0702351a39384b81c0b65b2311838482b81c0b65b22d1636480b81c0b65b22d163547e381c0cb65ad56a8a450d15ece0703559233377381c0dc650c8da03116c8c05c6e0700c09d0e0700c09d8e0700bc9e2e0700bc9eae0700bc9f2e0700c09fae0700c0a00e0700c0a08e0700c4a0ee0700c8a14e0700cca1ae0700d0a20e0700d4a26e0700d8a2ae0700dca30e0700e4a34e0700eca38e0700f0a3ee0700f8a40e070100a42e07010ca44e070114a44e070120a46e070128a44e070134a42e070140a3ee07014ca3ae070158a36e070168a32e070174a2ce070184a28e070194a22e0701a4a1ee0701b4a1ae0701c8a14e0701d8a10e0701eca0ae070200a06e070214a02e0702289fee07023c9fae0702549f6e07026c9f2e0702849eee07029c9e8e0702b89e4e0702d49dee0702f89d6e0703209c4e070364a5d1c19746065b14195c486550f194c3464f0b1934286490919142063f0818ec206350918b42c400000000000000000000001acbe16e2ec5c0ba171381c0b9271b81c0ba272381c0bb272381c0bc272b81c0be272b81c0c0272b81c0c4272381c0c7271b81c0cc271381c0d12703684001e4e217ab81c0de27bb81c0da27cb81c0d727d381c0d427db81c0d127e381c0ce27eb81c0cb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨144,152,240,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 13749 :=
  Segment.checked (readColumns 128 0x1f4e0703289f4e0703209f4e0703149f4e07030c9f4e0703009f4e0702f89f4e0702f09f4e0702e49f4e0702dc9f4e0702d49f4e0702cc9f4e0702c09f2e0702b89f2e0702b09f2e0702a89f0e0702a09eee07029c9ece0702949eae0702909e8e0702889e4e0702849e2e0702809e0e07027c9dce0702749dae0702709d6e07026c9d2e07026c9cee0702689cae0702689c6e0702649c09916fa605b89816ca605aa98168a6059899162a6857a9b15b274558a1179b81c0da27fb81c0d6284381c0d3288381c0d028bb81c0ce28f381c0cc291b81c0c9294b81c0c7297381c0c6299b81c0c429bb81c0c229e381c0c12a0381c0c02a2381c0bf2a4381c0be2a5b81c0be2a7381c0bd2a9381c0bd2aab81c0bd2abb81c0bd2ad381c0bd2aeb81c0be2afb81c0be2b0b81c0bf2b1b81c0c02b2b81c0c22b3381c0c32b4381c0c52b4b81c0c72b5381c0c82b5b81c0ca2b5b81c0cc2b6381c0ce2b6381c0d02b6381c0d22b6381c0d52b6381c0d72b6381c0d92b5b81c0dc2b5381c0de2b4b846d0e51b3ba86ccee1b23cc6c4f81b03f46bd031adc246b10f1aa45869f2074b81c0d43a34b1e0e070330deae07031c9f2e0703109f8e070304a00e0702f8a06e0702f4a0ce0702eca12e0702e4a18e0702e0a1ee0702dca24e0702d8a28e0702d4a2ee0702d0a34e0702cca3ce0702c8a42e0702c4a4ae0702bca52e0702b8a5ce0702b8a6ae0702b4a78e0702b0a88e0702aca98e0702a8aa4e0702a4aaee0702a0ab6e07029cabee070298ac6e070298acce070294ad4e070294adae070294ae0e070290ae72994b81c0a43bb4ae56e070290ef12c96381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 12442 :=
  Segment.checked (readColumns 128 0x8d381c09349914e32e070249244338c381c09148904e2ce07023d1e3e38a381c08e470f0e24e0702391c3b387b81c08d468e4e18e0702311837384b81c0b65b22d1635482b81c0b55aa291434480b81c0b55aa29143347e381c0cb65ad56a89448c95ece0703559030377381c0dc650bcd9e2f16c8b85c4e0700b89cee0700b49d8e0700b49e0e0700b49e8e0700b49f0e0700b49f8e0700b89fee0700b8a06e0700bca0ce0700bca12e0700c0a18e0700c4a1ee0700c8a24e0700d0a28e0700d4a2ee0700dca32e0700e0a36e0700e8a3ae0700f0a3ee0700f8a3ee070104a40e07010ca40e070118a40e070120a40e07012ca3ce070138a3ae070144a36e070154a32e070160a2ee070170a2ae07017ca24e07018ca20e07019ca1ce0701b0a18e0701c0a14e0701d4a0ee0701e4a0ae0701f8a06e07020ca02e0702249fee0702389fae0702509f8e0702649f4e0702809f0e0702989eae0702b49e6e0702d09e0e0702f49d8e07031c9c4e07036480000000000000000000000000000000000001aabd16e2e85c0b9171381c0b9271b81c0b9271b81c0ba272381c0bb272381c0bd272b81c0c0272381c0c3272381c0c7271b81c0cb271381c0d127036840001e2e0179b81c0dd27ab81c0d927b381c0d627c381c0d327c381c0d027cb81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨152,160,224,240,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 13916 :=
  Segment.checked (readColumns 128 0x81b81c0c5282381c0c3282381c0c0282381c0bd282381c0bb281b81c0b9281b81c0b6281b81c0b4281b81c0b1281b81c0af281381c0ad281381c0ab280b81c0a9280b81c0a7280381c0a5280381c0a327fb81c0a127eb81c0a027e381c09e27db81c09d27cb81c09c27c381c09a27b381c09927ab81c098279b81c097278b81c096277b81c095276b81c095275b81c094274b81c094273b81c093272381c093271381c09326fa4c5b89316c24c5a69416725458e951602585729815826c5eae070368a00e070358a12e07034ca22e070340a30e070338a3ce070330a46e070324a52e070320a5ce070318a64e070310a6ee07030ca76e070308a7ee070304a86e070300a8ce0702fca94e0702fca9ae0702fcaa0e0702fcaa6e0702fcaace0702fcab0e0702fcab6e070300abae070304abee070308ac2e07030cac6e070310ac8e070318acae07031cacce070324acee07032cad0e070334ad0e07033cad2e070344ad2e07034cad2e070354ad2e07035cad0e070364ad0e07036cacee070374acce01b2b906c8e81b1bb06c2f11afbd86bafb1ad4046b1061aac306a3131a646c6892775b81c0d3378b81c0cd27b381c0c927d381c0c627eb81c0c3280b81c0c2282381c0c0283b81c0be285381c0bd286b81c0bc288381c0ba289b81c0b928b381c0b828cb81c0b628e381c0b5290381c0b4292381c0b2294b81c0b0297381c0af29a381c0ad29d381c0ac2a0b81c0aa2a4381c0a82a7381c0a72aa381c0a52ac381c0a42ae381c0a22b0381c0a22b1b81c0a12b3b81c0a02b5381c09f2b6b81c09f2b8381c09f2b9b81c09f2bab81c0a02) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 12757 :=
  Segment.checked (readColumns 128 0x8fb81c0944a120e3ce07024d264638e381c09249110e36e070245224138cb81c090480fce2ce07023d1e3d38a381c08e470f0e22e0702351a3a387381c08c460e0e14e0702d96c8c460dd20ce0702d96c8b458d5202e0702d56a8a450d11f8e07032d96b55aa29143357ab81c0d6640c8dd8e07037594313688c05b830172381c02f274b81c02f276b81c02f279381c02f27b381c02f27d381c02f27eb81c030280b81c030282b81c031284381c032285b81c033287381c034288b81c03528a381c03628b381c03828cb81c03928db81c03b28e381c03d28eb81c03f28f381c04128fb81c044290381c046290381c048290381c04b28fb81c04e28f381c05128e381c05428d381c05828c381c05b28ab81c05f289b81c063288b81c067287381c06b286381c06f285381c073284381c078282b81c07d281b81c081280b81c08627fb81c08c27eb81c09127e381c09727d381c09c27c381c0a327b381c0a927a381c0b0279381c0b7277b81c0c0275381c0cb2000000000000000000000000000000000000683005b2bb16fae05c4e0702dc9c6e0702dc9cae0702dc9cce0702e09cee0702e49cee0702ec9cee0702f49cee0703009cee0703109cce0703209c8e0703309c4e0703489c0dd107d3a45f8e017eb81c0dc27fb81c0d8280381c0d5280b81c0d1281381c0ce281b81c0cb281b81c0c82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨152,160,224,240,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13735 :=
  Segment.checked (readColumns 128 0x80381c0c7280381c0c4280381c0c2280381c0bf280381c0bd280381c0bb280381c0b8280381c0b627fb81c0b427fb81c0b227fb81c0af27f381c0ad27f381c0ab27eb81c0a927eb81c0a727e381c0a627db81c0a427d381c0a327c381c0a127bb81c0a027b381c09f27a381c09d279b81c09c278b81c09b277b81c09a277381c099276381c098275381c098274381c097273381c097271b81c09727025c5bc9616da5c5b09716a26059e98164a645849b15d2705649f107b381c0d9280b81c0d5285381c0d2289381c0d028c381c0ce28fb81c0cc292381c0ca295381c0c8297b81c0c629a381c0c529c381c0c429e381c0c32a0381c0c22a2381c0c12a4381c0c12a5b81c0c02a7b81c0c02a9381c0c02aab81c0c02abb81c0c02ad381c0c12aeb81c0c12afb81c0c22b0b81c0c32b1b81c0c42b2b81c0c52b3381c0c72b3b81c0c82b4381c0ca2b4b81c0cc2b5381c0ce2b5381c0cf2b5b81c0d12b5b81c0d32b5b81c0d52b5b81c0d72b5381c0d92b5381c0dc2b4b81c0de2b43846cee51b33a46caee1b1bc86c2f71afbf06bb021ad4206af0e1a9c5069d1c1a3ca1d6e07034cde4e0703309ece0703209f4e0703149fce070308a04e070300a0ae0702fca10e0702f4a16e0702f0a1ce0702e8a22e0702e4a28e0702dca2ee0702d8a34e0702d4a3ce0702cca42e0702c8a4ae0702c0a54e0702bca5ee0702b4a6ae0702b0a76e0702aca86e0702a4a94e0702a0aa0e070298aaae070290ab4e07028cabce070288ac4e070288acae070284ad0e070280ad8e070280adee070280ae4e070280aeae070280aef2b95b81c0a03) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 12784 :=
  Segment.checked (readColumns 128 0x8fb81c09349918e3ce070249244438e381c09148904e34e070241203f38c381c08f478f4e2ce0702391c3b38a381c08d468e4e22e0702311838387381c08b458d8e14e0702d56a8a450d120ce0702d56a8a450cd202e07032d96b55aa25123257e381c0cb65ad56a89448c55eae0703598e30376b81c0dd650bcda02e16d8b45c6e0700b49d0e0700b49dae0700b49e2e0700b49eae0700b49f2e0700b49fae0700b4a00e0700b8a08e0700bca0ee0700bca14e0700c0a1ae0700c4a20e0700cca26e0700d0a2ae0700d8a30e0700dca34e0700e4a36e0700eca38e0700f4a3ae0700fca3ae070104a3ce070110a3ce070118a3ae070124a3ae070130a36e07013ca32e070148a30e070158a2ae070164a26e070174a22e070184a1ee070194a1ae0701a4a16e0701b4a12e0701c8a0ee0701d8a0ae0701eca06e070200a02e070214a00e0702289fce0702409f8e0702549f6e07026c9f2e0702849eee0702a09eae0702bc9e6e0702dc9dee0702fc9d6e07032880000000000000000000000000000000000019cc016c2e85bcb81702dc5c6e0702d89c8e0702dc9cae0702dc9cce0702e49cee0702ec9cee0702f49cee0703009cce07030c9cae07031c9c8e0703309c4e0703489c0dd1079bbc5f0e117d381c0dd27e381c0d927eb81c0d627f381c0d327fb81c0d027fb81c0cd280381c0ca2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)

def b14 : Box := ⟨152,160,240,256,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c0 : Segment b14 0 128 13897 :=
  Segment.checked (readColumns 128 0x1f6e0703289f6e07031c9f8e0703149f8e0703089f8e0703009f8e0702f49fae0702ec9fae0702e09fae0702d89fae0702d09fae0702c49f8e0702bc9f8e0702b49f8e0702ac9f8e0702a49f6e07029c9f4e0702949f2e07028c9f0e0702889eee0702809ece07027c9eae0702749e8e0702709e4e07026c9e2e0702649dee0702609dce07025c9d8e07025c9d4e0702589d0e0702549cce0702549c6e0702509c09416fa505b69316c24c5a893167a4c59094160a545749515925c5eae070368a02e070358a14e07034ca22e070340a30e070334a3ce07032ca48e070320a52e070318a5ce070310a66e070308a70e070300a78e0702fca80e0702f8a88e0702f0a90e0702eca96e0702eca9ce0702e8aa2e0702e8aa8e0702e8aaee0702e8ab4e0702ecab8e0702ecabee0702f0ac2e0702f4ac6e0702f8acae0702fcacce070304ad0e07030cad2e070310ad4e070318ad4e070320ad6e070328ad8e070330ad8e070338ad8e070344ad8e07034cad8e070354ad8e07035cad6e070368ad4e070370ad4e01b4b886d0e71b33ac6caf01b1bd46c2fa1afc006b9051acc2c6ad131a8c71d4e07034ce972677b81c0cc39f4dde8e07031cdeee0703109f6e0703049fce0702fca02e0702f4a08e0702eca0ee0702e8a14e0702e4a1ae0702e0a1ee0702dca24e0702d8a2ae0702d4a2ee0702d0a34e0702cca3ce0702c8a42e0702c4a4ae0702c0a54e0702bca5ee0702b8a6ee0702b4a80e0702b0a90e0702aca9ce0702a4aa8e0702a0ab0e0702a0ab8e07029cac0e070298ac6e070298acee070294ad4e070294adb2693381c0a43b84a250e070290ee52994b81c0a43) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b14c128 : Segment b14 128 256 12828 :=
  Segment.checked (readColumns 128 0x8db81c0964b12ce34e070251284838cb81c09349918e2ee070249244438b381c09148908e28e0702412040388b81c08f478f8e1ee0702391c3c386381c0b75ba351a3a484381c0b75ba351a39482b81c0b65b2311837480381c0cb65ad96c8b458d95f6e070339923537ab81c0d7638d0dd8e07037594333688c85b631171b81c031274381c030276381c030278b81c03027ab81c03027cb81c03027e381c031280381c031281b81c032283381c032285381c033286381c034287b81c035289381c03728ab81c03828bb81c03a28cb81c03b28e381c03d28f381c03f290381c041290b81c043291381c046291b81c048291b81c04b291b81c04e290b81c051290381c05428f381c05728db81c05a28cb81c05e28bb81c06228a381c066289381c06a287b81c06e286381c072285381c077284381c07b282b81c080281b81c085280b81c08b27fb81c09027e381c09627d381c09b27c381c0a227b381c0a827a381c0af278b81c0b7277381c0bf275381c0ca29449865f19197c5465d1219643c6570c19542865108193c1864b05191c146430418fc1063b0418d41462d0618942440000000000000000000001aec116f2f85c0bd171381c0bd271b81c0bd271b81c0be272381c0c0272381c0c3272381c0c6272381c0c9271b81c0ce271381c0d32703744001e2e017a381c0dd27b381c0da27bb81c0d627cb81c0d327d381c0d027db81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b14_ok : Covered b14 := finish (Segment.join b14c0 b14c128 (by decide) (by decide)) (by decide)

def b15 : Box := ⟨152,160,240,256,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c0 : Segment b15 0 128 13707 :=
  Segment.checked (readColumns 128 0x7bb81c0cc27c381c0ca27c381c0c727c381c0c527c381c0c227c381c0c027cb81c0bd27cb81c0bb27cb81c0b927cb81c0b627cb81c0b427c381c0b227c381c0b027c381c0ae27c381c0ac27bb81c0aa27b381c0a827ab81c0a627a381c0a5279b81c0a3279381c0a2278b81c0a0278381c09f277381c09e276b81c09d276381c09c275381c09b274381c09a273381c099272381c099271381c0982702605ba9816da5c5ae9716a25c5a0971652605869915e26856a9b154a845ece070364a02e070354a14e070348a24e070340a32e070334a3ee07032ca4ae070324a54e07031ca60e070314a68e07030ca72e070304a7ae070300a82e0702fca8ae0702f8a92e0702f4a9ae0702f0aa0e0702f0aa6e0702f0aace0702f0ab2e0702f0ab8e0702f0abce0702f4ac2e0702f4ac6e0702f8acae0702fcacee070300ad0e070308ad2e070310ad6e070314ad8e07031cad8e070324adae07032cadae070334adce07033cadce070344adce070350adce070358adce070360adae07036cad8e070374ad8e01b5b906d4e81b43b06cef11b2bd86c6fb1b0c046bd071adc346b1141a9c75d4e070348e9b2878381c0cb3a0cdde8e07031cdf0e07030c9f8e0703009fee0702f8a04e0702f0a0ae0702e8a10e0702e4a16e0702dca1ce0702d8a22e0702d4a26e0702d0a2ce0702cca32e0702c8a38e0702c4a3ee0702c0a46e0702bca4ee0702b8a56e0702b4a60e0702b0a70e0702aca82e0702a8a92e0702a4aa0e0702a0aad1b8db81c0a73ad381c0a72af381c0a62b1381c0a62b2b81c0a52b4381c0a52b649a4ce070294edf2793b81c0a43b94a652e070290eeb2a95381c0a53) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b15c128 : Segment b15 128 256 12514 :=
  Segment.checked (readColumns 128 0x236e0702552a4938d381c09349918e32e070249244438bb81c09148908e2ae070241203f389b81c08f478f4e22e0702391c3c387b81c08d468e8e18e0702d96c8c460e1210e0702d96c8b458d920ae0702d96c8b458d5200e07032d96b55aa29143457db81c0cf638c8deae07035d8c31376381c0dd650c0da02f16d8bc5c6e0700b89cee0700b89d8e0700b89e0e0700b89e8e0700b89f0e0700b89f8e0700b89fee0700bca04e0700bca0ce0700c0a12e0700c4a18e0700c8a1ce0700cca22e0700d0a26e0700d8a2ce0700dca30e0700e4a34e0700eca38e0700f4a3ce0700fca40e070104a40e070110a40e070118a42e070124a40e070130a3ee07013ca3ae070148a36e070154a32e070164a2ee070170a2ae070180a24e070190a20e0701a0a1ce0701b0a18e0701c4a12e0701d4a0ee0701e8a0ae0701fca06e070210a02e0702249fee07023c9fae0702509f6e0702689f2e0702849eee07029c9eae0702b89e4e0702d89dee0702fc9d4e07032880002451b19145c6431519044c63d1118e44463311100000000000000000000000000006bb005babd1702f05c4e0702f09c6e0702f49c6e0702f89c8e0703009c8e0703089c8e0703149c6e0703249c6e0703349c4e07034c9c0dd1000753945e0e0179381c0dc27a381c0d827ab81c0d527b381c0d227bb81c0cf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b15_ok : Covered b15 := finish (Segment.join b15c0 b15c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨144,160,224,256,81920,98304⟩ := (cutF 90112 (cutA 152 (cutB 240 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutB 240 (cutF 86016 b4_ok b5_ok) (cutF 86016 b6_ok b7_ok))) (cutA 152 (cutB 240 (cutF 94208 b8_ok b9_ok) (cutF 94208 b10_ok b11_ok)) (cutB 240 (cutF 94208 b12_ok b13_ok) (cutF 94208 b14_ok b15_ok))))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
