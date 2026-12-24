import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
def b0 : Box := ⟨48,56,256,276,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c0 : Segment b0 0 128 13949 :=
  Segment.checked (readColumns 128 0x89b81c0b1289381c0af289381c0ad288b81c0ab288381c0a9287b81c0a7287381c0a5286b81c0a3286381c0a2285381c0a0284381c09f283b81c09e282b81c09d281b81c09c280b81c09b27fb81c09a27eb81c09927d381c09927bb81c09927ab81c098279381c098277b81c098276381c098274b81c098273381c098271b81c09926fa645b49a169a685969b16226c5d4e070379729e37bb81c0da280381c0d7283b81c0d4287381c0d228a381c0cf28cb81c0cd28f381c0ca291381c0c8293b81c0c7295b81c0c5297381c0c4299381c0c429ab81c0c329c381c0c329db81c0c329f381c0c32a0381c0c42a1b81c0c42a2b81c0c52a3b81c0c62a4b81c0c72a5b81c0c82a6381c0ca2a6b81c0cb2a7b81c0cd2a7b81c0cf2a8381c0d12a8381c0d32a8381c0d52a8381c0d72a8381c0d92a7b81c0db2a7381c0dd2a6b80698e41a53a0690ed1a33c8686f81a03f86770619ac3c6531d1000000072b81c0dc278b81c0d227bb81c0cd27e381c0ca280b81c0c8282b81c0c6284b81c0c5286b81c0c4288b81c0c328ab81c0c228cb81c0c128f381c0c0291381c0bf293b81c0be296381c0bd298b81c0bc29b381c0bb29db81c0b92a0381c0b82a2b81c0b62a5381c0b52a7b81c0b32aa381c0b22ac381c0b02ae381c0ae2b0381c0ac2b2381c0ab2b3b81c0aa2b5381c0a82b6b81c0a82b8381c0a72b9381c0a62bab81c0a62bc381c0a62bd381c0a62be381c0a72bf381c0a72c0b81c0a82c1381c0aa2c2381c0ab2c3381c0ad2c4381c0af2c4b81c0b22c5b81c0b42c6381c0b72c6b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b0c128 : Segment b0 128 256 12745 :=
  Segment.checked (readColumns 128 0x202e0700c89f8e0700c49ece0702211030378381c0b45a2211030473381c0de6b8bcdb82f173b81c02f277381c02f27a381c02f27cb81c02f27f381c02f281381c030283381c030285381c031287381c032288b81c03328a381c03428bb81c03628cb81c03728e381c03928f381c03a28fb81c03c290b81c03e291381c040291b81c042292381c045292b81c047292b81c04a293381c04c293381c04f292b81c052292381c055291381c059290381c05c28eb81c06028d381c06328bb81c06728a381c06b289381c070287b81c074286381c078285381c07d283b81c082282b81c086281b81c08b280381c09027f381c09527e381c09b27d381c0a027c381c0a527b381c0ab27a381c0b1279381c0b7278381c0be276381c0c729b48dcee070348e711919c45466d1319ac446670f1994386610d1974306590c194c3064d0d191c3863d111000000000000061aa0598a3169a805b29e16f2705c09c171381c09c272381c09c272b81c09c273381c09d273b81c09e274381c0a0274381c0a1274b81c0a3274b81c0a5275381c0a8275381c0ab275381c0ae275381c0b1274b81c0b5274381c0b9273b81c0be273381c0c4272381c0ca271381c0d3200823d060ee9184b88616e0186b81c0db287381c0d8287b81c0d5288381c0d2288b81c0cf289381c0cc289381c0c9289b81c0c6289b81c0c3289b81c0c128a381c0be28a381c0bb28a381c0b9289b81c0b6289b81c0b42) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b0_ok : Covered b0 := finish (Segment.join b0c0 b0c128 (by decide) (by decide)) (by decide)

def b1 : Box := ⟨48,56,256,276,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c0 : Segment b1 0 128 13849 :=
  Segment.checked (readColumns 128 0x21ee0702d0a1ee0702c8a1ce0702c0a1ae0702b8a1ae0702b0a18e0702a8a16e0702a0a12e070298a10e070294a0ee070290a0ae070288a06e070284a04e070280a00e07027c9fce0702789f8e0702749f4e0702749eee0702709eae0702709e4e0702709dee0702709d8e0702709d4e0702709cee0702709c8e0702709c09d16ea745ae9e16827858e9f1602805d4e07037968a537bb81c0da280b81c0d7284381c0d4287b81c0d228a381c0cf28d381c0cd28fb81c0cb291b81c0ca294381c0c8296381c0c7297b81c0c6299b81c0c529b381c0c529cb81c0c429e381c0c429fb81c0c52a1381c0c52a2381c0c52a3381c0c62a4b81c0c72a5381c0c82a6381c0c92a7381c0cb2a7b81c0cc2a8381c0ce2a8b81c0d02a8b81c0d12a9381c0d32a9381c0d52a9381c0d72a8b81c0da2a8b81c0dc2a8381c0de2a7b8469ce51a63a8694ef1a43d068afa1a0c0067b0719bc406571f1000000072b81c0dc279381c0d127c381c0cc27eb81c0c9281381c0c7283381c0c5285381c0c3287381c0c2289381c0c128b381c0c028db81c0bf28fb81c0be292381c0bd294381c0bc296b81c0bb299381c0ba29bb81c0b929eb81c0b82a1381c0b72a3b81c0b62a6381c0b42a8b81c0b32ab381c0b12ad381c0b02af381c0ae2b1381c0ad2b3381c0ab2b4b81c0aa2b6381c0a92b7b81c0a92b9381c0a82bab81c0a72bbb81c0a72bd381c0a72be381c0a72bfb81c0a72c0b81c0a82c1b81c0a92c2b81c0aa2c3b81c0ac2c4381c0ad2c5381c0af2c6381c0b22c6b81c0b52c7381c0b82c7b81c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b1c128 : Segment b1 128 256 12536 :=
  Segment.checked (readColumns 128 0x80b81c03027e381c02f27b381c087438b8de0e0702d16887438b51cce070379ae2d36e0b05cce0700b09dce0700b09e6e0700b09f2e0700b49fae0700b4a04e0700b4a0ce0700b8a14e0700bca1ae0700c0a22e0700c4a28e0700c8a2ce0700cca32e0700d4a36e0700d8a3ae0700e0a3ce0700e8a40e0700f0a42e0700f8a44e070100a44e07010ca46e070114a46e070120a46e070128a46e070134a46e070140a42e07014ca3ee07015ca3ae070168a34e070178a30e070188a2ae070198a26e0701a8a20e0701b8a1ce0701c8a18e0701dca12e0701eca0ee070200a0ae070214a06e070228a02e07023c9fee0702509fae0702649f6e07027c9f2e0702909eee0702a89eae0702c09e6e0702d89e2e0702f89dae0703189cee070348a6b1f19ac6c6671819945866115197c4c65b12195c48651121934486451418e46040000000000000186a61662845a69e16ca705bc9b1702685c4e0702689c6e0702689c8e07026c9cae0702709cce0702749cee0702789d0e0702809d2e0702889d2e0702909d2e07029c9d4e0702a89d4e0702b49d2e0702c49d2e0702d09d0e0702e49cee0702f89cce07030c9c8e0703289c4e07034c800200ef18239860ce1184381c0de285381c0db285b81c0d8286381c0d5286b81c0d2287381c0cf287381c0cc287b81c0c9287b81c0c6287b81c0c4288381c0c1288381c0be288381c0bc288381c0b9287b81c0b72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b1_ok : Covered b1 := finish (Segment.join b1c0 b1c128 (by decide) (by decide)) (by decide)

def b2 : Box := ⟨48,56,276,296,81920,86016⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c0 : Segment b2 0 128 14255 :=
  Segment.checked (readColumns 128 0x21ce0702d4a1ce0702cca1ae0702c4a1ae0702b8a1ae0702b0a18e0702a8a16e0702a0a14e070298a12e070290a10e07028ca0ce070284a0ae070280a06e07027ca02e070274a00e0702709fce07026c9f8e0702689f4e0702649f0e0702609eae0702609e6e07025c9e0e07025c9dae0702589d4e0702589cee0702589c8e0702589c09616e2585aa9716625c58a97175381c0de5e264deee070369649d380b81c0d7284381c0d3287b81c0d028ab81c0cd28d381c0ca28fb81c0c7292381c0c5294381c0c2296381c0c0298381c0bf29a381c0be29bb81c0bd29d381c0bc29eb81c0bc2a0381c0bc2a1b81c0bd2a2b81c0bd2a4381c0be2a5381c0bf2a6381c0c02a7381c0c12a7b81c0c32a8b81c0c42a9381c0c62a9b81c0c82aa381c0ca2aa381c0cc2aab81c0cf2aab81c0d12aab81c0d32aab81c0d52aa381c0d82aa381c0da2a9b81c0dc2a93806a2e31a7b9c69aec1a5bc4690f61a2bf06850319ec2866d1310000072381c0db277b81c0d027ab81c0cb27d381c0c727f381c0c5281381c0c3283381c0c1284b81c0c0286381c0bf288381c0bf28a381c0be28c381c0bd28e381c0bd290381c0bd292381c0bc294b81c0bc297381c0bc29a381c0bb29d381c0ba2a0381c0ba2a2b81c0b92a5381c0b82a7b81c0b72aa381c0b52acb81c0b42aeb81c0b32b0381c0b22b2381c0b12b3b81c0b02b5381c0af2b6b81c0ae2b7b81c0ad2b9381c0ad2bab81c0ac2bbb81c0ac2bd381c0ac2be381c0ac2bf381c0ad2c0381c0ae2c1381c0af2c2381c0b02c3381c0b22c3b81c0b42c4b81c0b62c5381c0b92c5b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b2c128 : Segment b2 128 256 13311 :=
  Segment.checked (readColumns 128 0x200e0700d09f6e0700cc9ece0702251232377b81c0b55aa251231473381c0de6b8c4db830173381c030276b81c030279b81c03027c381c03027eb81c030280b81c031282b81c031284b81c032286b81c033288381c034289b81c03528bb81c03628d381c03728eb81c038290381c03a291381c03c291b81c03e292b81c040293b81c042294381c044294b81c046295381c049295381c04b295b81c04e295b81c051295b81c054294b81c057293b81c05b292381c05e290b81c06228f381c06628db81c06a28c381c06e28a381c072288b81c076287381c07b285b81c07f284381c084282b81c089281b81c08e280381c09327f381c09827db81c09e27cb81c0a327bb81c0a927a381c0af29f4b9e4e0702d8e832677b81c0bd3a1c7dd8e070318e8b1873381c0d23a2c4068b0b1a2420687041a1404682ff19fbf467cfb19ebe8676f919d3e0670f719b3dc66af6199bd8662f6197bdc65af71953e0650f81933e4646fa1903f063afd18d3fc62d0210000652a85a6a716ca945bca417028c5c0a3171381c0a4271b81c0a5271b81c0a6272381c0a8272b81c0a9272b81c0ac273381c0ae273381c0b1273381c0b4273381c0b8273381c0bb273381c0c0272b81c0c5272381c0cb271381c0d42000007e39c600e2181381c0de282381c0db283381c0d8284381c0d5284b81c0d2285381c0cf285b81c0cc286381c0c9286381c0c6286b81c0c3286b81c0c0287381c0bd287381c0bb287381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b2_ok : Covered b2 := finish (Segment.join b2c0 b2c128 (by decide) (by decide)) (by decide)

def b3 : Box := ⟨48,56,276,296,86016,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c0 : Segment b3 0 128 14122 :=
  Segment.checked (readColumns 128 0x214e0702e4a14e0702d8a14e0702d0a12e0702c8a12e0702bca10e0702b4a0ee0702aca0ce0702a4a0ae0702a0a08e070298a06e070294a02e07028ca00e0702889fce0702849fae0702809f6e07027c9f2e0702789eee0702749eae0702709e6e07026c9e0e0702689dce0702689d6e0702689d0e0702689cae0702689c4e0702689bc9a16ca685a49a16526c5849b175381c0de5c278df0e07036956a5380b81c0d7284b81c0d4287b81c0d128ab81c0ce28db81c0cb290381c0c8292b81c0c6294b81c0c4296b81c0c2298b81c0c129ab81c0c029c381c0bf29db81c0be29f381c0be2a0b81c0be2a2381c0be2a3b81c0bf2a4b81c0c02a5b81c0c02a6b81c0c22a7b81c0c32a8b81c0c42a9381c0c62aa381c0c72aab81c0c92aab81c0cb2ab381c0cd2ab381c0cf2ab381c0d22abb81c0d42ab381c0d62ab381c0d92aab81c0db2aa381c0dd2a9b806a4e41a83a469eee1a63cc694f81a3bf86870519f43066f1610000072381c0db278381c0cf27b381c0ca27db81c0c627fb81c0c3281b81c0c1283b81c0c0285381c0bf287381c0be289381c0bd28ab81c0bc28cb81c0bb28eb81c0bb290b81c0bb293381c0ba295b81c0ba298381c0ba29b381c0b929e381c0b92a0b81c0b82a3b81c0b72a6381c0b72a8b81c0b62ab381c0b52adb81c0b42afb81c0b22b1b81c0b22b3381c0b12b4b81c0b02b6381c0af2b7b81c0af2b9381c0ae2ba381c0ae2bbb81c0ad2bd381c0ad2be381c0ad2bf381c0ad2c0381c0ae2c1381c0ae2c2381c0af2c3381c0b12c4381c0b22c5381c0b42c5b81c0b72c6381c0b92c7381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b3c128 : Segment b3 128 256 13159 :=
  Segment.checked (readColumns 128 0x80381c03127db81c088440c0dece0702211030377b81c0b45a221102f473381c0de6b8b8db82e173381c02d276b81c02d279b81c02d27c381c02d27e381c02e280b81c02e282b81c02f284381c02f286381c030287b81c031289b81c03228b381c03328cb81c03528e381c03628fb81c038290b81c039291381c03b292381c03d292b81c040293381c042293b81c044294381c047294381c049294381c04c294381c04f293b81c052293381c055291b81c059290b81c05c28f381c06028db81c06428cb81c06828b381c06c289b81c070288381c075286b81c079285381c07e284381c083282b81c088281b81c08d280b81c09227f381c09727e381c09d27d381c0a227c381c0a827ab81c0ae279b81c0b529f4b1e0e0702f4e832376381c0c53a1c6dcee070344e89131a243c6870b1a1420683051a040c67f0119f3fc678fd19dbf0672fb19c3ec66cfa19a3e8666f9198be465ef9196be8656fa194bec64cfb1923f0642fd18f3f86370018c408621091005f2c0596a8169a945b2a316f2885c0a21702885c4e0702889c6e07028c9c6e0702949c8e0702989cae0702a09cae0702a89cae0702b49cce0702c09cce0702cc9cce0702dc9cce0702ec9cce0702fc9cae0703149c8e07032c9c4e07034c8000001eee817e38c5fce0180b81c0dc281381c0d9282381c0d5282b81c0d2283381c0cf283b81c0cc284381c0c9284381c0c6284b81c0c3284b81c0c1285381c0be285381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b3_ok : Covered b3 := finish (Segment.join b3c0 b3c128 (by decide) (by decide)) (by decide)

def b4 : Box := ⟨48,56,256,276,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c0 : Segment b4 0 128 13725 :=
  Segment.checked (readColumns 128 0x85b81c0b8285b81c0b5285381c0b3285381c0b1284b81c0af284381c0ad283b81c0ab283381c0aa282b81c0a8281b81c0a7281381c0a6280381c0a527f381c0a427eb81c0a327db81c0a227cb81c0a127b381c0a027a381c0a0278b81c0a0277b81c0a0276381c09f275381c09f273b81c0a0272381c0a02702805bca116ca845a6a216628c586a415e2985d4e0703789f0e070368a02e07035ca12e070350a1ee070348a2ae070340a36e070338a40e070330a48e070328a52e070324a5ae070320a62e07031ca68e070318a70e070318a76e070318a7ce070318a82e070318a86e070318a8ce07031ca90e07031ca94e070320a98e070324a9ce070328a9ee070330aa0e070334aa4e07033caa4e070340aa6e070348aa6e070350aa6e070358aa6e070360aa6e070368aa4e070370aa4e01a8b8869ee61a73ac698f01a4bd468cfb1a1c0867f0919c448659211000000072b81c0dc279381c0d027cb81c0cb27f381c0c8281b81c0c5283b81c0c3285b81c0c2288381c0c028a381c0bf28c381c0be28e381c0bd290b81c0bc292b81c0bb295381c0ba297b81c0ba29a381c0b929cb81c0b829f381c0b72a2381c0b62a4b81c0b52a7381c0b32a9b81c0b22ac381c0b12ae381c0b02b0381c0ae2b2381c0ad2b4381c0ac2b5b81c0ab2b7381c0aa2b8b81c0a92ba381c0a92bbb81c0a82bcb81c0a82be381c0a82bf381c0a82c0b81c0a82c1b81c0a92c2b81c0aa2c3b81c0ab2c4b81c0ac2c5b81c0ae2c6381c0b02c7381c0b22c7b81c0b52c8b81c0b82c9381c0bb2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4c128 : Segment b4 128 256 12308 :=
  Segment.checked (readColumns 128 0x202e0700b49f8e0702190c2c37b381c086430b0de0e0702cd6686430ad1cce070379ae2a36e0a85cce0700a89dae0700a89e6e0700a89f0e0700a89fae0700aca02e0700aca0ae0700b0a12e0700b0a1ae0700b4a20e0700b8a26e0700c0a2ce0700c4a30e0700cca34e0700d0a36e0700d8a3ae0700e0a3ce0700e8a3ee0700f0a40e0700f8a42e070100a42e07010ca42e070118a42e070120a42e07012ca40e070138a3ee070144a3ae070154a36e070160a32e070170a2ce070180a28e070190a24e0701a0a20e0701b0a1ce0701c4a16e0701d4a12e0701e8a0ee0701fca0ae07020ca06e070220a04e070238a00e07024c9fce0702609f8e0702749f4e07028c9f2e0702a49eee0702bc9e8e0702d89e4e0702f49dce0703149d0e070344825f2319748065b1e1964706551b19446864b1a190c7040000000000000000186a416627c5a49d16c26c5ba9a1702645c4e0702649c6e0702649c8e0702689cae07026c9cce0702709cee0702749d0e07027c9d0e0702849d2e07028c9d2e0702989d2e0702a49d2e0702b09d2e0702c09d2e0702d09d0e0702e09cee0702f49cce07030c9c8e0703289c4e07034c80001f8ec180394606e1182b81c0de283381c0db283b81c0d8284381c0d5284b81c0d2285381c0cf285381c0cc285b81c0c9285b81c0c7285b81c0c4286381c0c1286381c0bf286381c0bc285b81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b4_ok : Covered b4 := finish (Segment.join b4c0 b4c128 (by decide) (by decide)) (by decide)

def b5 : Box := ⟨48,52,256,276,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c0 : Segment b5 0 128 14163 :=
  Segment.checked (readColumns 128 0x212e0702e4a10e0702dca0ee0702d4a0ee0702cca0ce0702c4a0ae0702c0a08e0702b8a06e0702b4a02e0702aca00e0702a89fee0702a09fae07029c9f8e0702989f4e0702949f0e0702909ece07028c9e8e07028c9e4e0702889e0e0702889dae0702849d6e0702849d0e0702849cce0702849c6e0702849c0a116f2845b4a216b2885a0a3164a8c582a5178b81c0da58ab0dfae070358a0ae070350a18e070344a26e07033ca32e070334a3ce07032ca46e070324a4ee070320a58e07031ca60e070318a66e070314a6ee070310a74e070310a7ae070310a80e070310a86e070314a8ce070314a90e070318a94e07031ca98e070320a9ce070324aa0e070328aa2e07032caa4e070334aa8e070338aa8e070340aaae070348aaae070350aaae070358aaae070360aaae070368aa8e070374aa8e01a938c6a2e71a83b069cf11a5bd8690fc1a2c086830919dc486611f1000000077381c0d427bb81c0cc27eb81c0c7281b81c0c4283b81c0c1286381c0bf288381c0be28a381c0bc28cb81c0bb28eb81c0ba291381c0b9293381c0b8295b81c0b7298381c0b729ab81c0b629d381c0b529fb81c0b42a2381c0b32a5381c0b22a7b81c0b12a9b81c0b02ac381c0af2ae381c0ad2b0b81c0ac2b2b81c0ab2b4b81c0aa2b6381c0a92b7b81c0a82b9381c0a72bab81c0a62bc381c0a62bdb81c0a52beb81c0a52c0381c0a52c1381c0a52c2b81c0a62c3b81c0a62c4b81c0a72c5b81c0a82c6b81c0aa2c7381c0ac2c8381c0ae2c8b81c0b02c9b81c0b32ca381c0b62cab81c0ba2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5c128 : Segment b5 128 256 12897 :=
  Segment.checked (readColumns 128 0x204e0700a89fae0700a49eee0702150a29378381c0b2592110828473381c0dd6d0a0dc4e07009c9d6e07009c9e2e07009c9eee07009c9f8e0700a0a00e0700a0a08e0700a0a10e0700a4a18e0700a8a20e0700aca26e0700b0a2ce0700b4a30e0700bca34e0700c0a38e0700c8a3ce0700cca40e0700d4a42e0700dca44e0700e4a44e0700f0a46e0700f8a46e070104a46e07010ca46e070118a44e070124a42e070130a40e07013ca3ce07014ca38e070158a34e070168a30e070178a2ce070188a28e070198a24e0701a8a20e0701b8a1ce0701cca18e0701e0a14e0701f0a10e070204a0ee070218a0ae070230a06e070244a02e070258a00e0702709fce0702849f8e07029c9f4e0702b89f0e0702d09eae0702f09e2e0703109d4e070344a6721199c7c6651c198c686611919745c65b16195c58653161934586471718f46c4000000000000184a11652705a29916ba5c5b8961702545c4e0702549c6e0702549c8e0702589cce07025c9cee0702609d0e0702649d0e07026c9d2e0702749d4e07027c9d4e0702849d6e0702909d6e07029c9d6e0702a89d6e0702b89d4e0702c89d4e0702dc9d2e0702f09d0e0703089cce0703249c8e070348801f4f51803ac604e618238860ae0183381c0dc283b81c0da284381c0d7284381c0d4284b81c0d2284b81c0cf285381c0cd285381c0ca285381c0c8285381c0c5285381c0c3285381c0c0284b81c0be284b81c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b5_ok : Covered b5 := finish (Segment.join b5c0 b5c128 (by decide) (by decide)) (by decide)

def b6 : Box := ⟨52,56,256,276,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c0 : Segment b6 0 128 14193 :=
  Segment.checked (readColumns 128 0x84381c0ba284381c0b8283b81c0b6283381c0b4283381c0b2282b81c0b0282381c0af281b81c0ad280b81c0ab280381c0aa27fb81c0a927eb81c0a727e381c0a627d381c0a527c381c0a427bb81c0a327ab81c0a2279b81c0a2278381c0a1277381c0a1276381c0a1274b81c0a0273b81c0a0272381c0a0271381c0a026fa845b6a116ba845a4a216628c588a3175b81c0dc5ca9cdf2e070360a04e070350a14e070348a22e07033ca2ee070334a38e07032ca42e070324a4ce070320a54e07031ca5ce070318a64e070314a6ce070310a72e070310a7ae070310a80e070310a86e070310a8ae070310a90e070314a94e070318a98e070318a9ce070320aa0e070324aa2e070328aa6e07032caa8e070334aaae07033caace070340aace070348aace070350aace070358aace070364aace07036caaae070374aa8e01a9b906a4e81a83b469cf21a63dc692fd1a340c6830a19dc4c66121100000073381c0db27a381c0ce27db81c0c9280381c0c5282b81c0c2285381c0c0287381c0be289381c0bd28b381c0bb28d381c0ba28fb81c0b9291b81c0b8294381c0b7296b81c0b7299381c0b629bb81c0b529e381c0b42a0b81c0b32a3b81c0b22a6381c0b12a8b81c0b02aab81c0af2ad381c0ae2af381c0ad2b1b81c0ab2b3381c0aa2b5381c0a92b6b81c0a82b8381c0a82b9b81c0a72bb381c0a62bcb81c0a62be381c0a52bf381c0a52c0b81c0a52c1b81c0a52c2b81c0a62c4381c0a72c5381c0a82c5b81c0a92c6b81c0ab2c7b81c0ad2c8381c0af2c9381c0b22c9b81c0b52ca381c0b82) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6c128 : Segment b6 128 256 12909 :=
  Segment.checked (readColumns 128 0x208e0700ac9fee0700a89f4e0702150a29379b81c0b2592110828475b81c0c964ac96484420a15b828173b81c027277381c02727a381c02727cb81c02827f381c028281381c028283381c029285381c02a287381c02a289381c02b28ab81c02d28bb81c02e28cb81c02f28e381c03128eb81c03328fb81c034290381c036290b81c038291381c03b291b81c03d291b81c03f291b81c042291b81c045291b81c047291381c04a290b81c04e28fb81c05128eb81c05428db81c05828cb81c05c28bb81c06028ab81c064289b81c068288b81c06c287b81c071286b81c075285b81c07a284b81c07f283b81c084283381c089282381c08e281381c094280381c09927f381c09f27eb81c0a527db81c0ab27cb81c0b127b381c0b8279b81c0c1277381c0cb299c906691f199c706651a198c606611619745465b14195c50653141934506471518fc604000000000000186a2165a745a49b16c2645ba9817025c5c4e07025c9c6e07025c9cae0702609cce0702609cee0702689d0e07026c9d0e0702749d2e07027c9d4e0702849d4e0702909d4e0702989d4e0702a89d4e0702b49d4e0702c49d4e0702d49d2e0702e89d0e0702fc9cee0703189cae0703389c0db1007ebb8600e8181390608e0182b81c0dd283381c0db283b81c0d8283b81c0d5284381c0d3284381c0d0284b81c0ce284b81c0cb284b81c0c8284b81c0c6284b81c0c3284b81c0c1284b81c0bf284381c0bc2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b6_ok : Covered b6 := finish (Segment.join b6c0 b6c128 (by decide) (by decide)) (by decide)

def b7 : Box := ⟨48,56,276,296,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c0 : Segment b7 0 128 13996 :=
  Segment.checked (readColumns 128 0x20ae0702f0a0ae0702e8a0ae0702e0a0ae0702d4a0ae0702cca08e0702c4a06e0702bca04e0702b4a04e0702aca00e0702a89fee0702a09fce07029c9f8e0702989f6e0702909f2e07028c9eee0702889ece0702849e8e0702809e4e07027c9e0e07027c9dae0702789d6e0702789d0e0702789cae0702749c4e0702789be9e16da785ac9e16727c58c9f15fa805d4e07037966a437c381c0da281381c0d7284b81c0d4288381c0d128b381c0ce28e381c0cc290b81c0c9293381c0c7295381c0c5297381c0c4299381c0c229b381c0c129cb81c0c129eb81c0c02a0381c0c02a1b81c0c02a2b81c0c02a4381c0c02a5381c0c12a6b81c0c22a7b81c0c32a8b81c0c42a9381c0c52aa381c0c72aab81c0c82ab381c0ca2abb81c0cc2abb81c0ce2ac381c0d02ac381c0d32ac381c0d52ac381c0d72abb81c0d92abb81c0dc2ab381c0de2aab886a8e61a93ac6a0ef1a73d4696fa1a44006890719fc386711810000072381c0db278b81c0cf27bb81c0c927e381c0c5280381c0c2282381c0c0284381c0be286381c0bd287b81c0bc289b81c0bb28bb81c0ba28db81c0b928fb81c0b9291b81c0b9294381c0b9296381c0b8299381c0b829c381c0b829eb81c0b72a1b81c0b72a4b81c0b62a7381c0b52a9b81c0b52ac381c0b42aeb81c0b32b0b81c0b22b2b81c0b12b4381c0b12b5b81c0b02b7381c0b02b8b81c0af2ba381c0af2bbb81c0ae2bcb81c0ae2be381c0ae2bf381c0ae2c0b81c0ae2c1b81c0ae2c2b81c0af2c3b81c0b02c4b81c0b12c5381c0b32c6381c0b52c6b81c0b72c7b81c0ba2c8381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7c128 : Segment b7 128 256 12978 :=
  Segment.checked (readColumns 128 0x80381c02f27db81c087438b8dece07021d0e2d377b81c0b359a190c2c473381c0de6b0b0db82b173381c02b276b81c02b279381c02b27bb81c02b27e381c02b280381c02c282381c02c284381c02d285b81c02e287b81c02f289381c03028ab81c03128c381c03228db81c03428f381c03528fb81c037290b81c039291381c03b291b81c03d292381c040292b81c042293381c045293381c047293381c04a293381c04d292b81c050291b81c053290b81c05728f381c05a28e381c05e28cb81c06228bb81c06628a381c06a289381c06f287b81c073286b81c078285381c07d284381c081283381c086281b81c08b280b81c09127fb81c09627eb81c09c27db81c0a127cb81c0a727b381c0ad27a381c0b4278b81c0bc29f4a1dae070314e831f73b81c0d13a145c685121a0c3c6830c1a042467f0719f41067b0319dc046750019cbfc66efe19b3f4668fd199bf0662fc197bf065afc195bf0652fd193bf464afe1913fc6410018ec046350318a41c40180ad165a985a6a316ca845baa01702805c0a0171381c0a1271381c0a2271b81c0a3272381c0a5272381c0a7272b81c0a9272b81c0ac273381c0af273381c0b2273381c0b6273381c0ba273381c0bf272b81c0c4272381c0cb271b81c0d32000000007b3945f4e017e381c0dd27f381c0da27fb81c0d7280b81c0d3281381c0d0281b81c0cd282381c0ca282381c0c7282b81c0c5282b81c0c2282b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b7_ok : Covered b7 := finish (Segment.join b7c0 b7c128 (by decide) (by decide)) (by decide)

def b8 : Box := ⟨48,56,276,296,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c0 : Segment b8 0 128 13848 :=
  Segment.checked (readColumns 128 0x80b81c0c1280b81c0be280b81c0bc280381c0b9280381c0b7280381c0b527fb81c0b327f381c0b127eb81c0af27e381c0ae27db81c0ac27d381c0ab27c381c0aa27bb81c0a827ab81c0a727a381c0a6279381c0a5278381c0a4277381c0a3276381c0a3275381c0a2274381c0a2272b81c0a2271381c0a22702885b8a216ba885a4a316528c584a415d2985d6e0703789f2e070368a04e07035ca14e070350a22e070344a2ee07033ca3ae070330a44e070328a4ee070320a56e07031ca5ee070314a66e070310a6ee07030ca76e070308a7ce070308a82e070304a88e070304a8ee070304a92e070308a98e070308a9ce07030caa0e070310aa4e070314aa8e070318aaae070320aaee070324ab0e07032cab0e070334ab2e07033cab2e070344ab2e07034cab2e070358ab2e070360ab2e070368ab0e070374aaee01ab38c6aae81a9bb06a2f11a7bd869afc1a4c0868b091a04406731a10000072b81c0db278b81c0ce27c381c0c827eb81c0c4281381c0c1283381c0bf285381c0bd286b81c0bb288b81c0ba28ab81c0b928c381c0b828e381c0b8290b81c0b7292b81c0b7294b81c0b7297381c0b6299b81c0b629cb81c0b629fb81c0b52a2b81c0b52a5b81c0b52a8381c0b42aab81c0b42ad381c0b32afb81c0b22b1b81c0b22b3b81c0b12b5381c0b12b6b81c0b02b8381c0b02b9b81c0af2bb381c0af2bcb81c0af2be381c0ae2bf381c0ae2c0b81c0ae2c1b81c0af2c2b81c0af2c3b81c0b02c4b81c0b12c5b81c0b22c6b81c0b32c7381c0b52c8381c0b72c8b81c0ba2c9381c0bd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b8c128 : Segment b8 128 256 12794 :=
  Segment.checked (readColumns 128 0x7fb81c02d27db81c086430b0dece0702190c2b377b81c0b359a150a2a473381c0de6b0a4db629173381c029276b81c029279381c02927bb81c02927e381c029280381c029282381c02a283b81c02b285b81c02c287381c02c288b81c02e28a381c02f28bb81c03028d381c03228eb81c03328f381c035290381c037290b81c039291381c03b291b81c03e291b81c040292381c043292381c045292381c048291b81c04b291381c04e290381c05128f381c05528e381c05928d381c05c28c381c06028b381c064289b81c069288b81c06d287b81c072286381c076285381c07b284381c080283381c085282381c08a281381c08f280381c09527f381c09a27e381c0a027d381c0a627bb81c0ad27ab81c0b4279381c0bb29c4c1dce070310e7d2474381c0d13a046c681161a044c67f1019f43467d0b19ec206790619dc146730419c40866f0119ac04669001993fc662ff197bfc65aff195bfc652ff193bfc64aff191c006430118f4046370318bc1840182aa1662905a6a116ca805ba9f17027c5c09f171381c0a0271381c0a1271b81c0a2272381c0a4272381c0a6272b81c0a8272b81c0ab272b81c0ae273381c0b1273381c0b5273381c0b9273381c0be272b81c0c4272381c0ca271b81c0d320000000000793945ece017c381c0dc27d381c0d927e381c0d527eb81c0d227f381c0cf27fb81c0cc27fb81c0c9280381c0c6280381c0c32) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b8_ok : Covered b8 := finish (Segment.join b8c0 b8c128 (by decide) (by decide)) (by decide)

def b9 : Box := ⟨48,56,296,316,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c0 : Segment b9 0 128 13643 :=
  Segment.checked (readColumns 128 0x81b81c0bf281b81c0bc281b81c0ba281b81c0b7281b81c0b5281b81c0b2281381c0b0281381c0ae280b81c0ac280381c0ab27fb81c0a927f381c0a727eb81c0a627db81c0a527d381c0a327cb81c0a227bb81c0a127ab81c0a0279b81c09f278b81c09e277b81c09d276b81c09d275b81c09c274381c09b272b81c09b271381c09b26fa6c5b49b16926c5909b16026c5d2e0703796c9e37bb81c0da280381c0d7284381c0d4287381c0d028ab81c0cd28d381c0ca28fb81c0c7292381c0c4294381c0c1296b81c0bf298b81c0bd29a381c0bc29c381c0bb29db81c0ba29fb81c0b92a1381c0b92a2381c0b92a3b81c0ba2a5381c0ba2a6381c0bb2a7381c0bc2a8381c0bd2a9381c0bf2a9b81c0c02aab81c0c22ab381c0c42abb81c0c62ac381c0c82ac381c0ca2acb81c0cc2acb81c0cf2acb81c0d12acb81c0d32acb81c0d62ac381c0d82abb81c0db2ab381c0de2aab806a6e51a93a869eef1a6bd4694fb1a3c086850a19ec4c66720100071b81c0db276381c0d0278b81c0cb27ab81c0c727c381c0c427db81c0c227f381c0c0280b81c0bf282381c0be283b81c0bd285381c0bd286b81c0bc288381c0bc289381c0bc28ab81c0bd28cb81c0bd28e381c0bd290381c0bd293381c0bd296381c0bd29a381c0bd29db81c0bd2a1b81c0bc2a5381c0bc2a8381c0bb2aab81c0bb2acb81c0ba2aeb81c0ba2b0b81c0b92b2381c0b82b3b81c0b82b5b81c0b72b6b81c0b62b8381c0b62b9b81c0b52bb381c0b52bc381c0b42bd381c0b42beb81c0b42bfb81c0b52c0b81c0b62c1b81c0b72c2381c0b82c3381c0ba2c3b81c0bc2c4b81c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b9c128 : Segment b9 128 256 12959 :=
  Segment.checked (readColumns 128 0x7f381c03627d381c08b458d4deae0702291434377b81c0b55aa291433473381c0de6b0ccdb832173381c032276381c031279381c03127b381c03127db81c03227fb81c032281b81c032283381c033285381c034286b81c034288381c035289b81c03728b381c03828c381c03928db81c03b28eb81c03c28fb81c03e291381c040292381c042293381c044293381c046293b81c049293b81c04c294381c04e294381c051293b81c054292b81c057291b81c05b290b81c05e28f381c06228e381c06628cb81c06a28b381c06e289b81c072288381c077286b81c07b285381c080283b81c085282381c08a281381c08f27fb81c09427eb81c09a27d381c09f27c381c0a527ab81c0ab279b81c0b1278381c0b72a04bddce0702fce892675381c0c73a3475cae07034ce91141a443868f0a1a3c1468d011a2bf468afa1a23dc686f51a13cc682f119fbbc67cee19ebb4676ec19d3b0670eb19bbac66aea199ba8662ea197ba865aea195bac652eb193bb0648ec1913b463eee18dbbc630f1189bd061afb1065acc5a8af16dab45c0ac1702b45c0ae1702bc5c4e0702c49c4e0702cc9c6e0702d49c6e0702e09c8e0702ec9c8e0702fc9c8e07030c9c8e0703209c6e0703349c4e070354800000000001e0e317a381c0de27c381c0da27d381c0d627e381c0d227f381c0cf27fb81c0cb280381c0c8280b81c0c5281381c0c22) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b9_ok : Covered b9 := finish (Segment.join b9c0 b9c128 (by decide) (by decide)) (by decide)

def b10 : Box := ⟨48,56,316,336,81920,90112⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c0 : Segment b10 0 128 13644 :=
  Segment.checked (readColumns 128 0x1eee0703249f0e0703189f4e0703089f4e0702fc9f6e0702f09f8e0702e49f8e0702dc9f6e0702d49f6e0702c89f6e0702c09f4e0702b89f2e0702b09f2e0702ac9f0e0702a49ece0702a09eae0702989e8e0702949e4e07028c9e2e0702889dee0702849dae0702809d6e07027c9d2e0702789cee0702749c8e0702749c4e0702709be9c16d26c5a49b1642685829a174b81c0de5ba70deee07036958a1380381c0d7284381c0d3287b81c0cf28ab81c0cc28db81c0c8290381c0c4292b81c0c1294b81c0be297381c0bb299381c0b829b381c0b629cb81c0b529eb81c0b42a0381c0b42a1b81c0b32a3381c0b42a4b81c0b42a5b81c0b42a7381c0b52a8381c0b62a9381c0b72aa381c0b92ab381c0ba2ac381c0bc2acb81c0be2ad381c0c02adb81c0c32ae381c0c52ae381c0c72aeb81c0ca2aeb81c0cc2aeb81c0cf2aeb81c0d12aeb81c0d42ae381c0d62ae381c0d92adb81c0dc2ad381c0de2ac3886aee61aabac6a6f11a8bdc69cfd1a5c1068f0c1a14506771f1071381c0db275b81c0d0277b81c0c9279b81c0c527ab81c0c227c381c0bf27db81c0bc27eb81c0bb280381c0b9281381c0b8282b81c0b7283b81c0b7285381c0b6286381c0b7287381c0b7288b81c0b8289b81c0b928b381c0b928cb81c0ba28eb81c0bb291381c0bc295381c0bc29ab81c0bd2a0381c0bd2a4381c0bd2a7b81c0be2aa381c0be2ac381c0be2ae381c0be2b0381c0bd2b1b81c0bd2b3381c0bd2b4b81c0bc2b6381c0bc2b7b81c0bb2b9381c0bb2bab81c0ba2bbb81c0ba2bcb81c0ba2bdb81c0ba2bf381c0ba2bfb81c0bb2c0b81c0bc2c1b81c0bd2c2381c0bf2c3381c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b10c128 : Segment b10 128 256 13328 :=
  Segment.checked (readColumns 128 0x1f8e0700e49f0e070231183837a381c08c460dcddce0702d96c8b458d91cae06b0d49b634172b81c034275b81c033278b81c03327ab81c03327cb81c03327eb81c034280b81c034282381c034284381c035285b81c036287381c037288381c038289b81c03928b381c03a28c381c03c28db81c03d28eb81c03f28fb81c041290b81c042291b81c045292b81c047293381c049294381c04b295381c04e295b81c051295381c054294b81c057294381c05a293381c05e291b81c061290b81c06528f381c06928d381c06d28bb81c07128a381c075288381c07a286b81c07f285381c083283b81c088282381c08d280b81c09327f381c09827db81c09d27cb81c0a327b381c0a92a1cd9e6e0702bce912e78381c0b63a5c9ddae0702f8e9b1f75381c0c73a745dcae07034ce9f0f1a7c2469f041a73f869cfa1a6bd469af21a63bc696ec1a53a8692e81a439868ee51a338c688e21a1b84682e01a038067ce019eb80676e070378a72e070378a6ee070378a6ce070378a68e070378a64e070378a5ee0196380654e0193b80648e0190b8463ce118db8c630e418a398620eb185bc8419eb916bae05c0db6db59accc662e11c0b91702e85c0bd171381c0bf271381c0c2271b81c0c6271b81c0ca271b81c0cf271b81c0d620000000000000000075b81c0dd278381c0d6279b81c0d127ab81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b10_ok : Covered b10 := finish (Segment.join b10c0 b10c128 (by decide) (by decide)) (by decide)

def b11 : Box := ⟨48,56,296,316,90112,94208⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c0 : Segment b11 0 128 14174 :=
  Segment.checked (readColumns 128 0x1fae0703109fce0703049fce0702f89fce0702ec9fee0702e49fce0702d89fce0702d09fce0702c89fae0702c09f8e0702b89f6e0702b09f4e0702ac9f2e0702a49f0e0702a09ece0702989eae0702949e8e0702909e4e0702889e0e0702849dce0702809d8e07027c9d4e07027c9d0e0702789cae0702749c6e0702749c09c16e2705ae9c1682705909c160a705d6e0703796e9f37cb81c0da281381c0d6285381c0d3288b81c0d028bb81c0cd28eb81c0ca291381c0c7293b81c0c4295b81c0c2297b81c0bf299b81c0be29bb81c0bc29db81c0bb29f381c0ba2a1381c0ba2a2b81c0ba2a3b81c0ba2a5381c0ba2a6b81c0bb2a7b81c0bc2a8b81c0bd2a9b81c0be2aab81c0bf2abb81c0c12ac381c0c22acb81c0c42ad381c0c62adb81c0c92ae381c0cb2ae381c0cd2ae381c0cf2ae381c0d22ae381c0d42ae381c0d72adb81c0d92adb81c0dc2ad3806b2e21abb9c6aceb1aa3c06a4f51a7be8699001a4c1c68b0e19fc5866f2110072381c0da277b81c0cd27ab81c0c727cb81c0c227eb81c0bf280b81c0bc282381c0ba284381c0b8285b81c0b7287381c0b6289381c0b528ab81c0b528c381c0b528e381c0b528fb81c0b5291b81c0b5294381c0b6297381c0b629a381c0b629db81c0b72a1381c0b72a4381c0b72a7381c0b72aa381c0b72ac381c0b62aeb81c0b62b0b81c0b62b2381c0b62b4381c0b52b5b81c0b52b7381c0b52b8b81c0b42ba381c0b42bb381c0b42bcb81c0b42bdb81c0b32bf381c0b32c0381c0b32c1381c0b42c2381c0b42c3381c0b52c4381c0b62c5381c0b82c5b81c0ba2c6b81c0bc2c7381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b11c128 : Segment b11 128 256 13490 :=
  Segment.checked (readColumns 128 0x7f381c03127d381c088440c0deae070221102f377b81c0b45a21d0e2e473381c0de6b0b8db62d172b81c02d276381c02c279381c02c27b381c02c27db81c02d27fb81c02d281b81c02d283381c02e285381c02f286b81c030288381c031289b81c03228b381c03328cb81c03428db81c03628f381c038290b81c039291b81c03b292b81c03d293b81c03f294381c042294b81c044295381c047295381c049295b81c04c295381c04f294381c052293381c056292381c059291381c05d28fb81c06128e381c06528cb81c06928b381c06d289b81c072288381c076286b81c07b285b81c080284381c085282b81c08a281b81c08f280381c09427f381c09a27db81c0a027cb81c0a62a0cd9ece0702b0e8d2e7a381c0b33a449de0e0702ece952076b81c0c43a5c61cee070344e99101a5c2c697071a540c695001a4bf4690fa1a3be068cf61a2bd0688f31a1bc4684f01a03bc67eee19ebb4678ed19d3b0672ec19bbb066aeb199bac664eb1983ac65cec1963b0652ed1933b4646ee190bb863af018d3c862cf61883ed8ab0267aac5aca916e2a05c0a81702a45c0aa1702b05c4e0702b89c4e0702c09c6e0702c89c6e0702d49c8e0702e49c8e0702f09c8e0703049c8e0703189c8e0703309c6e07035080000000000001d4e5178b81c0de27a381c0d927bb81c0d527c381c0d127d381c0cd27db81c0ca27e381c0c72) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b11_ok : Covered b11 := finish (Segment.join b11c0 b11c128 (by decide) (by decide)) (by decide)

def b12 : Box := ⟨48,56,296,316,94208,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c0 : Segment b12 0 128 14019 :=
  Segment.checked (readColumns 128 0x7bb81c0c927c381c0c627c381c0c327cb81c0c027cb81c0bd27cb81c0bb27cb81c0b927cb81c0b627c381c0b427c381c0b227bb81c0b127b381c0af27ab81c0ad27a381c0ac279b81c0aa278b81c0a9278381c0a8277381c0a7276b81c0a5275b81c0a4274b81c0a3273b81c0a3272b81c0a2271b81c0a12702845baa016ca805a6a0166284588a115ea845d6e07037962a637cb81c0da281b81c0d6285b81c0d3288b81c0d028c381c0cd28eb81c0cb291b81c0c8294381c0c5296381c0c3298381c0c129ab81c0bf29c381c0be29e381c0bd29fb81c0bc2a1b81c0bc2a3381c0bb2a4b81c0bc2a5b81c0bc2a7381c0bc2a8381c0bd2a9381c0be2aa381c0bf2ab381c0c02ac381c0c22ad381c0c32adb81c0c52ae381c0c82ae381c0ca2aeb81c0cc2aeb81c0ce2af381c0d02af381c0d32af381c0d52aeb81c0d82aeb81c0da2ae381c0dd2adb806b4e41acba06aeed1aabc86a6f71a8bf069d021a542468d101a046066d2510072381c0da278381c0cd27b381c0c627d381c0c127f381c0be281381c0bb283381c0b9284b81c0b7286b81c0b5288381c0b4289b81c0b328bb81c0b328d381c0b328f381c0b3290b81c0b3292b81c0b3295381c0b4298381c0b429b381c0b429eb81c0b52a2381c0b52a5381c0b52a8381c0b52ab381c0b52adb81c0b52afb81c0b52b1b81c0b52b3b81c0b52b5381c0b52b6b81c0b52b8381c0b52b9b81c0b42bb381c0b42bcb81c0b42bdb81c0b42bf381c0b42c0381c0b42c1381c0b42c2b81c0b42c3b81c0b52c4381c0b62c5381c0b72c6381c0b82c7381c0ba2c7b81c0bc2c8381c0bf2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b12c128 : Segment b12 128 256 13363 :=
  Segment.checked (readColumns 128 0x1fce0700bc9f4e07021d0e2e37ab81c087438b4ddee07032994b359a190c2c573381ac2b26d8ac5cae0700a89d8e0700a89e2e0700a89ece0700a89f4e0700a89fce0700aca04e0700aca0ce0700b0a12e0700b0a18e0700b4a1ee0700b8a24e0700bca2ae0700c4a30e0700c8a34e0700d0a3ae0700d4a3ee0700dca42e0700e4a48e0700eca4ce0700f4a4ee070100a4ee070108a50e070114a50e07011ca50e070128a4ee070134a4ae070144a46e070150a42e070160a3ee07016ca3ae07017ca34e07018ca2ee07019ca2ae0701b0a24e0701c0a20e0701d4a1ae0701e4a16e0701f8a10e07020ca0ce070220a06e070238a02e07024c9fee0702649f8e07027c9f4e0702949eee0702aca85337a381c0b23a34ade2e0702e8e912376b81c0c43a546dcee070340e97131a5c3c6950a1a541c693031a4400690fe1a3bec68cf91a2bdc688f61a1bd0684f31a03c867ef119f3c0678ef19dbbc672ee19c3b866ced19a3b4664ed198bb465eed196bb4654ed1943b864aee1913bc63ef018e3c8630f5189be58ead2864099ea926b29c5b8a717029c5c0a71702a45c0aa1702b05c4e0702bc9c6e0702c49c6e0702d09c8e0702e09c8e0702f09c8e0703009cae0703149c8e07032c9c6e07034c80000000000000001d4e0177b81c0da279381c0d527a381c0d127ab81c0cd2) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b12_ok : Covered b12 := finish (Segment.join b12c0 b12c128 (by decide) (by decide)) (by decide)

def b13 : Box := ⟨48,56,316,336,90112,98304⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c0 : Segment b13 0 128 13185 :=
  Segment.checked (readColumns 128 0x1c4e0703689d0e0703489d8e0703349dce0703249dee0703149e0e0703089e0e0702fc9e2e0702f49e2e0702e89e0e0702e09e0e0702d89dee0702d09dee0702c89dce0702c49dae0702bc9d8e0702b49d6e0702b09d4e0702ac9d0e0702a49cee0702a09cae07029c9c6e07029c9c0a616fa945b8a516ba945a4a4164a90580a415c2945d4e0703789f0e070368a02e07035ca12e07034ca20e070340a2ee070334a38e070328a44e07031ca4ee070310a56e070304a60e0702fca68e0702f4a70e0702eca78e0702e8a7ee0702e4a84e0702e0a8ce0702e0a92e0702dca96e0702e0a9ce0702e0aa2e0702e4aa6e0702e4aaae0702ecaaee0702f0ab2e0702f4ab4e0702fcab8e070304abae07030cabce070314abce07031cabee070328ac0e070330ac0e070338ac0e070344ac0e07034cabee070358abee070364abce07036cabae070378ab8e11adb986b2eb1abbc06aaf51a9bec6a1021a6424691111a1468673271071b81c0db276381c0ce278b81c0c827ab81c0c327c381c0c027db81c0bd27eb81c0ba280381c0b8281b81c0b6282b81c0b5284381c0b4285b81c0b3286b81c0b3288381c0b3289381c0b328ab81c0b428bb81c0b428d381c0b528eb81c0b6290b81c0b7293381c0b8297381c0b829d381c0b92a2381c0ba2a6b81c0ba2a9b81c0bb2ac381c0bb2aeb81c0bb2b0b81c0bc2b2381c0bc2b4381c0bc2b5b81c0bc2b7381c0bc2b8b81c0bc2ba381c0bb2bbb81c0bb2bd381c0bb2be381c0bb2bf381c0bb2c0b81c0bb2c1b81c0bb2c2b81c0bc2c3381c0bd2c4381c0be2c5381c0bf2c5b81c0c12) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b13c128 : Segment b13 128 256 13249 :=
  Segment.checked (readColumns 128 0x1f8e070229143437c381c08a450ccde8e0702d56a89448c51dce07032d96b55aa251231572b81ac3026d8bc5cae0700bc9d6e0700b89e0e0700b89eae0700b89f2e0700b89f8e0700bca00e0700bca06e0700c0a0ce0700c0a12e0700c4a18e0700c8a1ee0700cca22e0700d0a28e0700d4a2ce0700dca30e0700e4a34e0700e8a38e0700f0a3ce0700f8a40e070100a42e070108a46e070114a48e07011ca4ae070128a4ce070134a4ae070140a48e07014ca44e070158a40e070168a3ce070178a36e070188a32e070198a2ce0701a8a28e0701b8a22e0701c8a1ce0701dca18e0701f0a12e070204a0ee070218a08e07022ca02e0702409fee0702589f8e07026c9f4e0702849eee07029c9eae0702b89e4e0702d4a8b3077b81c0bd3a4c9dd6e070318e971e73381c0d23a6c5469b0f1a6c2869b051a6c00698fc1a63e0696f51a5bcc694f01a4bb8690ec1a3ba868ce91a2b9c686e61a1394682e419fb8c67ce219e384676e119cb8066ee019ab80666e0198b8065ee0196380654e1193b84648e2190b8863ee318e390630e618a3a8620ef1853d994b6268ad05b0b4170355aaca652d0dc0b61702e05c0ba171381c0bd271b81c0c1271b81c0c4272381c0c9272381c0ce271b81c0d52000000000000000000000) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem b13_ok : Covered b13 := finish (Segment.join b13c0 b13c128 (by decide) (by decide)) (by decide)


set_option maxHeartbeats 8000000 in
theorem entire : Covered ⟨48,56,256,336,81920,98304⟩ := (cutB 296 (cutF 90112 (cutB 276 (cutF 86016 b0_ok b1_ok) (cutF 86016 b2_ok b3_ok)) (cutB 276 (cutF 94208 b4_ok (cutA 52 b5_ok b6_ok)) (cutF 94208 b7_ok b8_ok))) (cutF 90112 (cutB 316 b9_ok b10_ok) (cutB 316 (cutF 94208 b11_ok b12_ok) b13_ok)))

end EHP.Certificates.Pixel
open EHP.Certificates.Pixel EHP.Certificates.QuinticSineGrid

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro α hα β hβ f hf
  apply transpose entire
  refine ⟨?_,?_,?_⟩
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hα
  · simpa only [angle,Nat.cast_ofNat,Nat.cast_zero,mul_div_assoc] using hβ
  · simpa only [Nat.cast_ofNat] using hf
